(* The graph constructors and the Boolean evaluator are both extracted from Rocq. *)
open Root_net

let digits = [0; 1; 2; 3]
let digit d = (d land 2 <> 0, d land 1 <> 0)
let check condition message = if not condition then failwith message
let isqrt n =
  let rec search q = if (q+1)*(q+1) > n then q else search (q+1) in
  search 0

let stages = Array.init 5 root_stage
let step width (q,r) d =
  let g = stages.(width) and input = stage_input width q r (digit d) in
  (eval input g.emitted, (word_value input g.next_q, word_value input g.next_r))

(* These are three alternative register banks on the same before-edge wires.
   Only the testbench keeps the old A, for the independent oracle. *)
let public s = (s.saved_q, s.saved_accept)

let producer a =
  let b1, state = step 0 (0,0) (a / 4) in
  let b0, state = step 1 state (a mod 4) in
  (b1, b0, state)

let latch a =
  let _, _, (q,_) = producer a in rising_edge a q

let ceil_log2 states =
  let rec first k = if 1 lsl k >= states then k else first (k+1) in first 0

let late s d = read_saved s (digit d)
let suffix s ds =
  let rec run width state = function
    | [] -> []
    | d::rest -> let b, next = step width state d in b :: run (width+1) next rest
  in run 2 (s.full_q, s.full_r) ds

let final_root s ds = List.fold_left (fun q b -> 2*q + bit b) s.full_q (suffix s ds)

(* Probe the full bank's restoring stage after the first late digit. Its new
   remainder has four wires and its new root has three. Only this copy can
   drive the comparator that supplies flags to the second receiver. *)
let refresh full d =
  let input = stage_input 2 full.full_q full.full_r (digit d) and g = stages.(2) in
  let gt,eq = next_flags g in
  let saved = {saved_q = word_value input g.next_q; saved_accept = full.full_accept;
               saved_gt = eval input gt; saved_eq = eval input eq} in
  (saved, word_value input g.next_r)

(* The early receiver simply reads the verdict sampled by early_edge. *)
let bit_string bs = String.concat "" (List.map (fun b -> if b then "1" else "0") bs)
let rows () =
  let row a expected =
    let one = latch a in
    let result = bit_string (List.map (late one) digits) in
    check (one.saved_accept && one.saved_q = 2 && result = expected) "first testbench";
    Printf.printf "A=%d q=2 accept=1 gt=%d eq=%d | %s\n" a (bit one.saved_gt) (bit one.saved_eq) result
  in row 5 "0000"; row 6 "0111"; row 7 "1111"

module Wires = Set.Make(struct type t = wire let compare = Stdlib.compare end)
let rec visit seen w =
  if Wires.mem w seen then seen else
  let seen = Wires.add w seen in
  match w with
  | Pin _ | Const _ -> seen
  | Inv x -> visit seen x
  | And (x,y) | Or (x,y) | Xor (x,y) -> visit (visit seen x) y
let cone outputs = List.fold_left visit Wires.empty outputs
let gates nodes = Wires.cardinal (Wires.filter (function Pin _ | Const _ -> false | _ -> true) nodes)

let inventory cases =
  let g = checker_encoder in
  let checker = cone [g.accept] and encoder = cone [g.greater; g.equal] in
  let equivalent flag w =
    List.for_all (fun (a, s, _) ->
      let input = before_input a s.saved_q in eval input w = eval input flag) cases
  in
  let matches flag = Wires.cardinal (Wires.filter (equivalent flag) checker) in
  check (List.for_all (fun w -> Wires.mem w checker) g.residual) "residual outside checker";
  check (matches g.greater = 0 && matches g.equal = 0) "flag already present on a checker wire";
  check ((gates checker, gates (Wires.diff encoder checker), gates (cone [after_edge])) = (40,13,3))
    "gate inventory";
  Printf.printf "gates: checker=%d; extra encoder=%d; receiver=%d\n"
    (gates checker) (gates (Wires.diff encoder checker)) (gates (cone [after_edge]));
  Printf.printf "checker wires agreeing on all accepted inputs: gt=%d eq=%d\n"
    (matches g.greater) (matches g.equal);
  Printf.printf "restoring stage gates at incoming widths 0..4:";
  Array.iter (fun s -> Printf.printf " %d" (gates (cone (s.next_q @ s.next_r)))) stages;
  print_newline ()

(* For each pair, retain only the projected fields, give both copies the
   same query, and look for different required outputs at the output pin. *)
let miter cases keep queries answer =
  List.find_map (fun (a,x,r) -> List.find_map (fun (b,y,s) ->
    if a < b && keep a x r = keep b y s then
      List.find_map (fun d -> if answer x r d <> answer y s d then Some (a,b,d) else None) queries
    else None) cases) cases

let two_digit_table cases =
  let prefixes = List.filter_map (fun (_,s,full) -> if s.saved_q = 2 then Some full else None) cases in
  let row d e = List.map (fun s -> final_root s [d;e]) prefixes in
  let roots01 = row 0 1 and roots10 = row 1 0 in
  check (roots01 = [8;9;9;10;11] && roots10 = [8;9;10;10;11]) "two-digit roots";
  let distinct xs = List.length (List.sort_uniq compare xs) in
  check (distinct (List.combine roots01 roots10) = 5) "two queries must separate all five prefixes";
  List.iter (fun d -> List.iter (fun e ->
    check (distinct (row d e) < 5) "one two-digit query separated all five") digits) digits;
  Printf.printf "final roots for A=4..8\n";
  List.iter (fun (ds, roots) ->
    Printf.printf "%s   %s\n" ds (String.concat " " (List.map string_of_int roots)))
    ["01", roots01; "10", roots10]

let checks () =
  rows ();
  let cases = List.init 16 (fun a ->
    let high,low,(q,r) = producer a in
    let s = rising_edge a q and full = full_edge a q in
    check (2*bit high + bit low = q && q = isqrt a && r = a-q*q && s.saved_accept && full.full_accept && r = full.full_r)
      "producer and full handoff";
    a,s,full) in
  inventory cases;
  for a = 0 to 15 do
    for q = 0 to 3 do
      let s = rising_edge a q in
      check (s.saved_accept = (q*q <= a && a < (q+1)*(q+1))) "acceptance";
      if s.saved_accept then List.iter (fun d ->
        let target = isqrt (4*a+d) mod 2 = 1 in
        let held = clock_event false s (15-a) (3-q) in
        check (held = s) "closed register sampled the old bus";
        check (late held d = target && early_edge a q (digit d) = target) "timing control";
        let next,r = refresh (full_edge a q) d in
        let q' = 2*q + bit target in
        check (next.saved_q = q' && r = 4*a+d-q'*q' && next.saved_gt = (r>q') && next.saved_eq = (r=q'))
          "flags at second edge";
        List.iter (fun e -> check (late next e = (isqrt (4*(4*a+d)+e) mod 2 = 1))
          "second receiver") digits) digits
    done
  done;
  let late_out s _ d = late s d in
  let keep_flags _ s _ = public s, s.saved_gt, s.saved_eq in
  let keep_gt _ s _ = public s, s.saved_gt in
  let keep_eq _ s _ = public s, s.saved_eq in
  let public_only _ s _ = public s in
  check (miter cases public_only [()] (fun s _ () -> s.saved_q) = None) "stop miter";
  check (miter cases keep_flags digits late_out = None) "residual deletion";
  let without_eq = miter cases keep_gt digits late_out in
  let without_gt = miter cases keep_eq digits late_out in
  check (without_eq = Some (1,2,1) && without_gt = Some (1,3,0)) "disconnected flag";
  let nearest a = let q = isqrt a in
    (q + Bool.to_int (4*a > (2*q+1)*(2*q+1)), a <> q*q) in
  let round_only a s _ = public s, nearest a in
  check (miter cases round_only digits late_out = Some (5,6,1)) "rounding miter";
  check (nearest 5 = (2,true) && nearest 6 = (2,true)) "rounding control";
  let witness a b d =
    let x = latch a and y = latch b in
    Printf.printf "A=%d/%d d=%d -> radicands %d/%d, output pins %d/%d\n"
      a b d (4*a+d) (4*b+d) (bit (late x d)) (bit (late y d))
  in
  witness 1 2 1; witness 5 6 1;
  let six = latch 6 in
  check (late six 1 && not (late {six with saved_eq = false} 1)) "equality pin tied low";
  let tests = ref 0 in
  let rec suffixes depth =
    if depth = 0 then [[]] else [] ::
      List.concat_map (fun d -> List.map (List.cons d) (suffixes (depth-1))) digits in
  let menu = suffixes 3 in
  List.iter (fun (a,_,r) -> List.iter (fun ds ->
    let radicand = List.fold_left (fun acc d -> 4*acc+d) a ds in
    incr tests; check (final_root r ds = isqrt radicand) "suffix oracle") menu) cases;
  two_digit_table cases;
  check (miter cases keep_flags [[0;0;0]] (fun _ full ds -> suffix full ds)
         = Some (4,5,[0;0;0])) "flags lose the continuation";
  for q = 0 to 3 do
    let k = ceil_log2 (2*(q+1)) in
    let outputs = List.init (2*q+1) (fun r ->
      let full = full_edge (q*q+r) q in bit_string (suffix full (List.init k (fun _ -> 0)))) in
    check (List.length (List.sort_uniq String.compare outputs) = 2*q+1) "common zeros";
    Printf.printf "q=%d, %d zeros: %s\n" q k (String.concat " " outputs)
  done;
  Printf.printf "64 checker inputs; 64 accepted late digits and early controls; 256 two-digit runs; %d suffix runs passed.\n" !tests

let parse_prefix text =
  let a = int_of_string text in
  if a < 0 || a > 15 then invalid_arg "expected a prefix in 0..15";
  a

let parse_digit text =
  let d = int_of_string text in
  if d < 0 || d > 3 then invalid_arg "expected a base-four digit";
  d

let print_edge s =
  Printf.printf "edge q=%d accept=%d gt=%d eq=%d\n%!"
    s.saved_q (bit s.saved_accept) (bit s.saved_gt) (bit s.saved_eq)

let capture a =
  let s = latch a in
  print_edge s;
  s

let answer s text =
  let d = parse_digit text in
  Printf.printf "d=%d bit=%d\n" d (bit (late s d))

let run_two initial full =
  print_edge initial;
  Printf.printf "full record r=%d\n%!" full.full_r;
  let d = parse_digit (read_line ()) in
  let first = late initial d in
  let q = 2*initial.saved_q + bit first in
  Printf.printf "d=%d bit=%d q=%d\n%!" d (bit first) q;
  let next,r = refresh full d in
  check (next.saved_q = q) "one-bit and restoring stages disagree";
  Printf.printf "from full record r=%d gt=%d eq=%d\n%!" r (bit next.saved_gt) (bit next.saved_eq);
  let e = parse_digit (read_line ()) in
  let second = late next e in
  Printf.printf "d=%d bit=%d q=%d\n" e (bit second) (2*q + bit second)

let () =
  match Array.to_list Sys.argv with
  | [_] -> checks ()
  | [_; prefix] ->
    let saved = capture (parse_prefix prefix) in
    answer saved (read_line ())
  | [_; "--two-digits"; prefix] ->
    let a = parse_prefix prefix in
    let _,_,(q,_) = producer a in
    run_two (rising_edge a q) (full_edge a q)
  | [_; prefix; late_digit] ->
    let saved = capture (parse_prefix prefix) in answer saved late_digit
  | _ -> invalid_arg "usage: root-cut [A [digit]] | root-cut --two-digits A"

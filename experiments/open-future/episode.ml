module M = Model
module A = Apparatus

let check ok message = if not ok then failwith message
let bit = Bool.to_int
let fraction (q : M.q) =
  let n = M.decimal_z q.qnum and d = M.decimal_z (M.Zpos q.qden) in
  if d = "1" then n else n ^ "/" ^ d
let route = function M.Intact -> "intact" | M.Withheld -> "withheld" | M.Returned -> "returned"
let prep = function M.Alternative false -> "0" | M.Alternative true -> "1"
  | M.Relative false -> "+" | M.Relative true -> "-"
let command = function M.Read -> "read" | M.Recombine -> "recombine"
let verdict = function M.CertifiedOpen -> "certified open" | M.CertifiedClosed -> "certified closed"
  | M.Undecided -> "undecided" | M.Unreachable -> "unreachable"
let reports bytes = Bytes.to_seq bytes |> Seq.map Char.code |> List.of_seq
let hex xs = String.concat " " (List.map (Printf.sprintf "%02x") xs)
let records = List.sort_uniq compare
  (List.concat_map (fun w -> [M.record w false; M.record w true]) M.worlds)
let public_line bs =
  Printf.printf "bytes [%s]   %s (%d compatible handoffs)\n"
    (hex bs) (verdict (M.certify bs)) (List.length (M.candidates bs))

(* The head ends at the encoder. Only the stopped value, optional orientation,
   and the subsequent public selector go to the receiver. *)
let stopped_records = List.map (fun h -> M.stopped h, M.rising h) M.promised_heads
let head_report v orientation query =
  match M.continue_value v orientation query with
  | None -> "undecided"
  | Some q -> Printf.sprintf "%s (bit 2 = %d)" (fraction q) (bit (M.worked_bit q))

let causal_line limit u =
  let bytes = List.map bit (M.signals u) in
  let answer = match M.forecast limit u with M.CertifiedOpen -> "yes" | M.CertifiedClosed -> "no"
    | M.Undecided -> "undecided" | M.Unreachable -> "unreachable" in
  Printf.printf "deadline %s   ticks [%s]   ever restore? %s\n"
    (Option.fold ~none:"none" ~some:string_of_int limit) (hex bytes) answer

let use (packet : A.packet) (plan : M.procedure) =
  if plan.inverse && Option.is_none packet.tag then None
  else begin
    if plan.inverse then A.undo packet.carrier (Option.get packet.tag);
    Some (A.perform packet.carrier plan.measure)
  end

let ready_for_choice (packet : A.packet) =
  Option.iter (A.undo packet.carrier) packet.tag;
  A.perform packet.carrier

(* Dido's receipt endpoint cannot even take a carrier argument. *)
let inspect monitor =
  public_line (reports (A.public_bytes monitor ~receipt:false));
  let bs = reports (A.public_bytes monitor ~receipt:true) in
  public_line bs;
  bs

let successor_trial (packet : A.packet) bs =
  let knows_choice = M.certify bs = M.CertifiedOpen in
  let unknown c = M.possible_report bs c false && M.possible_report bs c true in
  if knows_choice && List.for_all unknown M.commands then
    print_endline "Dido: I do not know what the next bit will be. I do know that the choice of how to obtain it is still yours.";
  let call = ready_for_choice packet in
  if Option.is_some packet.tag then print_endline "Inverse complete with matching tag. Carrier still unmeasured.";
  print_endline "Successor command (read or recombine):"; flush stdout;
  let c = match read_line () with "read" -> M.Read | "recombine" -> M.Recombine
    | _ -> invalid_arg "expected read or recombine" in
  let y = call c in
  Printf.printf "%s -> binary report %d (one specimen)\n" (command c) (bit y)

let observer_catalogue () =
  print_endline "OBSERVER TRANSCRIPT";
  List.iter (fun (v,_) -> Printf.printf "stopped %s   late 2 -> %s\n"
    (fraction v) (head_report v None M.AppendTwo)) stopped_records;
  List.iter (fun (v,up) -> Printf.printf "stopped %s   orientation %s   late 2 -> %s\n"
    (fraction v) (if up then "rising" else "falling") (head_report v (Some up) M.AppendTwo)) stopped_records;
  check (M.bookmark_public = None) "bookmark receiver";
  print_endline "G H H   winner undecided; compatible rooted plays establish insufficiency";
  print_endline "Public record catalogue (independent handoffs)";
  List.iter public_line records;
  public_line [1;0];
  List.iter (fun n -> causal_line None (M.Silent n)) [0;1;2;3];
  List.iter (fun n -> causal_line (Some 3) (M.Silent n)) [0;1;2;3];
  causal_line (Some 3) (M.Back 2)

let exact_run r p plan =
  let run coin =
    let packet,_ = A.handoff r p ~coin in
    let receipt = reports (A.public_bytes packet.monitor ~receipt:true) in
    let expected = if M.actual r then M.CertifiedOpen else M.CertifiedClosed in
    check (M.certify receipt = expected) "earned certificate";
    use packet plan in
  match run false, run true with
  | Some a,Some b -> Some (M.coin_law (fun coin -> if coin then b else a))
  | None,None -> None
  | _ -> failwith "a capability depended on sampling entropy"

let route_laws r p undo =
  List.map (fun c -> Option.get (exact_run r p {M.inverse=undo; measure=c})) M.commands
let show_laws laws = String.concat "," (List.map fraction laws)
let rejected f = try f (); false with Invalid_argument _ -> true

let verify_device () =
  List.iter (fun r -> List.iter (fun p ->
    let packet,_ = A.handoff r p ~coin:false in
    List.iter (fun receipt -> check (reports (A.public_bytes packet.monitor ~receipt) =
      M.record (r,p) receipt) "wrong routing receipt") [false;true];
    List.iter (fun a -> check (exact_run r p a = M.execute (M.deliver r p) a)
      "device vs. procedure law") M.procedures) M.preps) M.routes;
  let one,_ = A.handoff M.Intact (M.Relative false) ~coin:true in
  ignore (A.perform one.carrier M.Read);
  check (rejected (fun () -> ignore (A.perform one.carrier M.Recombine))) "specimen spent twice";
  let x,_ = A.handoff M.Returned (M.Relative false) ~coin:true in
  let y,_ = A.handoff M.Returned (M.Relative true) ~coin:false in
  let tag = Option.get x.tag in
  check (rejected (fun () -> A.undo y.carrier tag)) "wrong tag accepted";
  A.undo x.carrier tag;
  check (rejected (fun () -> A.undo x.carrier tag)) "tag reused"

let verify_returns () =
  List.iter (fun p -> List.iter (fun c ->
    let law = M.coin_law (fun coin ->
      let held,vault = A.handoff M.Withheld p ~coin in
      let vault = Option.get vault in
      for n = 0 to 2 do
        check (M.observed0 n (Some 2) = M.Silent n &&
               M.observed0 n None = M.Silent n &&
               reports (A.public_bytes held.monitor ~receipt:true) = [0;1]) "silent tick"
      done;
      let back = A.return_tag vault in
      check (M.observed0 3 (Some 2) = M.Back 2 && back.carrier == held.carrier &&
             reports (A.public_bytes back.monitor ~receipt:true) = [1;1]) "coherent return";
      check (rejected (fun () -> ignore (A.return_tag vault))) "repeated delivery";
      let call = ready_for_choice back in call c) in
    check (law = M.reference p c) "delayed tag did not restore reference") M.commands) M.preps;
  Printf.printf "same stored tag after two silent ticks: all eight reference laws restored\n";
  for n = 0 to 4 do
    match M.observed0 n (Some n), M.observed0 n None with
    | M.Silent k,M.Silent j when k=n && j=n ->
      Printf.printf "%d silences: return on tick %d and never-return still share the prefix\n" n (n+1)
    | _ -> failwith "future witnesses"
  done

let verifier () =
  print_endline "VERIFIER TRACE";
  List.iter (fun h ->
    Printf.printf "head [%s]   stop %s   append 2 -> %s\n"
      (String.concat "," (List.map string_of_int h))
      (fraction (M.direct_value h M.Stop)) (fraction (M.direct_value h M.AppendTwo))) M.promised_heads;
  List.iter (fun (n,closing) -> Printf.printf "rooted move %d   G H H   strict winner %s (Rocq witness)\n"
    n (if closing then "closing" else "opening")) M.bookmark_examples;
  verify_device ();
  print_endline "P(report=1) as (read,recombine), on fresh specimens";
  Printf.printf "%-32s" "preparation";
  List.iter (fun p -> Printf.printf "%-12s" (prep p)) M.preps; print_newline ();
  let row label laws =
    Printf.printf "%-32s" label;
    List.iter (fun p -> Printf.printf "%-12s" (show_laws (laws p))) M.preps; print_newline () in
  let reference p = List.map (M.reference p) M.commands in
  let routed r undo p = route_laws r p undo in
  let reported p = List.map (M.reported_law p true) M.commands in
  let labelled p = List.map (fun c -> M.coin_law (M.simulate p c)) M.commands in
  List.iter (fun p ->
    let original = reference p and held = routed M.Withheld false p in
    check (labelled p = original && routed M.Intact false p = original &&
           routed M.Returned true p = original) "reference laws";
    check (held = routed M.Returned false p && held = reported p) "inaccessible phase") M.preps;
  row "reference" reference; row "intact" (routed M.Intact false);
  row "withheld" (routed M.Withheld false); row "returned, before inverse" (routed M.Returned false);
  row "returned, after inverse" (routed M.Returned true); row "measured tag, attempted inverse" reported;
  row "classical label and coin" labelled;
  let amplitudes stage a =
    Printf.printf "minus, recombine y=0, %s: tag amplitudes (%s,%s), mass %s, P(0)=%s\n"
      stage (M.decimal_z (M.amplitude M.Recombine a false false))
      (M.decimal_z (M.amplitude M.Recombine a false true))
      (M.decimal_z (M.mass M.Recombine a false)) (fraction (M.probability M.Recombine a false)) in
  let minus = M.prepare (M.Relative true) in
  amplitudes "intact" minus; amplitudes "marked" (M.mark minus);
  amplitudes "after inverse" (M.mark (M.mark minus));
  let bits = [false;true] in
  let unlabelled = List.concat_map (fun a -> List.map (fun b ->
    M.coin_law (fun coin -> if coin then b else a)) bits) bits in
  let fitting = List.filter (fun law -> List.for_all (fun p -> law = M.reference p M.Read) M.preps) unlabelled in
  check (fitting = []) "unlabelled sampler fits read";
  Printf.printf "Without a label or carrier: %d fair-coin maps, %d fit read on all preparations.\n"
    (List.length unlabelled) (List.length fitting);
  List.iter (fun r -> Printf.printf "actual handoff %-9s  %s   socket/pulse [%s]\n" (route r)
    (if M.actual r then "open" else "closed") (hex (M.record (r,M.Relative false) true))) M.routes;
  List.iter (fun bs ->
    let names = List.map (fun (r,p) -> route r ^ "/" ^ prep p) (M.candidates bs) in
    Printf.printf "compatible with [%s]: %s\n" (hex bs)
      (if names = [] then "none" else String.concat " " names)) (records @ [[1;0]]);
  verify_returns ()

let () =
  match Array.to_list Sys.argv with
  | [_;"verifier"] -> verifier ()
  | [_;("observer" | "live" as mode)] ->
    let rng = Random.State.make_self_init () in
    let pick xs = List.nth xs (Random.State.int rng (List.length xs)) in
    observer_catalogue ();
    print_endline "One handoff, before any measurement";
    (* The default starts with an empty socket and privately selects either
       legal route. The scheduler can later reconnect the same stored tag;
       Dido receives no vault and has no operation that summons it. *)
    let r = pick (if mode = "live" then M.routes else [M.Intact; M.Withheld]) in
    let packet,vault = A.handoff r (pick M.preps) ~coin:(Random.State.bool rng) in
    let bs = inspect packet.monitor in
    (match vault with
     | Some vault when mode = "observer" ->
       causal_line None (M.Silent 1); causal_line None (M.Silent 2);
       let back = A.return_tag vault in
       causal_line None (M.Back 2);
       successor_trial back (inspect back.monitor)
     | _ -> successor_trial packet bs)
  | _ -> invalid_arg "expected observer, verifier, or live"

module R = Receiver

let fraction (q : R.q) =
  R.decimal q.qnum ^ "/" ^ R.decimal (R.Zpos q.qden)

let integer s =
  match R.read_decimal s with
  | Some n -> n
  | None -> failwith "invalid decimal in handoff"

let positive s =
  match integer s with
  | R.Zpos p -> p
  | _ -> failwith "invalid denominator in handoff"

let read_fraction s =
  match String.split_on_char '/' s with
  | [n; d] -> { R.qnum = integer n; qden = positive d }
  | _ -> failwith "invalid fraction in handoff"

let save path (s : string R.handoff) =
  Out_channel.with_open_text path (fun out ->
    Printf.fprintf out "%S %S\n%s %s %s\n%s %s %s\n"
      s.first s.second (fraction s.current.live) (fraction s.current.lower)
      (fraction s.current.upper) (fraction s.frozen) (R.decimal s.log_cell.slot)
      (R.decimal (R.Zpos s.log_cell.denominator)))

let restore path =
  In_channel.with_open_text path (fun input ->
    Scanf.bscanf (Scanf.Scanning.from_channel input) "%S %S %s %s %s %s %s %s %!"
      (fun first second a lo hi b k d ->
        { R.first; second;
          current = { live = read_fraction a; lower = read_fraction lo; upper = read_fraction hi };
          frozen = read_fraction b; log_cell = { slot = integer k; denominator = positive d } }))

let show stage (s : string R.handoff) verdict =
  let edge q = fraction (R.qred q) in
  Printf.printf "%s | x [%s, %s) | log [%s, %s) | %s\n"
    stage (edge s.current.lower) (edge s.current.upper)
    (edge (R.left_edge s.log_cell)) (edge (R.right_edge s.log_cell))
    (Option.value verdict ~default:"undecided")

let report = function
  | "G" -> R.G
  | "H" -> R.H
  | _ -> failwith "expected a public G or H"

let select path first second tags =
  let watched = List.fold_left R.listen (R.join first) (List.map report tags) in
  let s = R.select watched second in
  save path s;
  show (String.concat " " tags) s (R.winner s)

let resume path tag =
  let s = restore path in
  let show_resumed mode next =
    let verdict = R.winner next in
    (match verdict with
     | Some h when h != s.first && h != s.second -> failwith "returned a different handle"
     | _ -> ());
    show (tag ^ mode) next verdict
  in
  let t = report tag in
  show_resumed " (saved log)" (R.hear_tag s t);
  show_resumed " (one more split)" (R.resume s t)

let () =
  match Array.to_list Sys.argv with
  | _ :: "save" :: path :: first :: second :: (_ :: _ as tags) ->
      select path first second tags
  | [_; "inspect"; path] ->
      let s = restore path in show "restored" s (R.winner s)
  | [_; "resume"; path; tag] -> resume path tag
  | _ -> failwith "usage: bookmark save FILE FIRST SECOND TAG... | bookmark inspect FILE | bookmark resume FILE TAG"

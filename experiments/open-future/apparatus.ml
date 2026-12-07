module M = Model

type carrier = { mutable joint : M.joint; coin : bool; mutable spent : bool }
(* The simulator stores the coherent amplitudes jointly. A tag grants access
   to that particular joint state. It contains no measured alternative. *)
type tag = { owner : carrier; mutable used : bool }
type monitor = M.panel
type packet = { carrier : carrier; tag : tag option; monitor : monitor }
type vault = { held : tag; panel : monitor; mutable delivered : bool }

(* Evaluate the four path coefficients at the edge. The new joint function
   closes over these integers alone, so it cannot call the preparation again. *)
let store_paths a =
  let blank = a false false, a true false in
  let tagged = a false true, a true true in
  fun b t -> let zero,one = if t then tagged else blank in if b then one else zero

let handoff route prep ~coin =
  let s = M.deliver route prep in
  let carrier = {joint = store_paths s.carrier; coin; spent = false} in
  let tag = {owner = carrier; used = false} in
  let packet = {carrier; tag = (if s.lights.socket then Some tag else None); monitor = s.lights} in
  let vault = if s.lights.copy_pulse && not s.lights.socket
    then Some {held = tag; panel = s.lights; delivered = false} else None in
  packet, vault

let return_tag vault =
  if vault.delivered then invalid_arg "tag already delivered";
  vault.delivered <- true;
  let carrier = vault.held.owner in
  let s = M.switch {M.carrier = carrier.joint; lights = vault.panel} M.ConnectTag in
  {carrier; tag = Some vault.held; monitor = s.lights}

let public_bytes monitor ~receipt =
  M.issue monitor receipt |> List.to_seq |> Seq.map Char.chr |> Bytes.of_seq

let undo carrier tag =
  if tag.owner != carrier || carrier.spent || tag.used then invalid_arg "inverse unavailable";
  tag.used <- true;
  carrier.joint <- M.mark carrier.joint

let perform carrier command =
  if carrier.spent then invalid_arg "carrier already measured";
  carrier.spent <- true;
  let q = M.probability command carrier.joint true in
  match M.sample q carrier.coin with
  | Some report -> report
  | None -> failwith "law outside the promised binary experiment"

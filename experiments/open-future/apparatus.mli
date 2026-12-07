(** The routing fixture owns any withheld tag. A successor receives one packet.
    Only the fixture supplies the preparation and private sampling bit. *)
type carrier
type tag
type monitor
type vault
type packet = { carrier : carrier; tag : tag option; monitor : monitor }

val handoff : Model.route -> Model.preparation -> coin:bool -> packet * vault option
val return_tag : vault -> packet
val public_bytes : monitor -> receipt:bool -> bytes
val undo : carrier -> tag -> unit
val perform : carrier -> Model.command -> bool

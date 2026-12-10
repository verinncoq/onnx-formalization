(* Command-line front end for the verified VNN-LIB parser.
   Usage: vnnlib_parser_runner FILE...
   For each file it prints one line: OK (with counts), LEX, PARSE or TIMEOUT.
   Exit code 0 if every file parsed, 1 otherwise. *)
open Rocq_vnnlib_parser

(* Rocq strings are extracted as OCaml char lists (ExtrOcamlString). *)
let explode s = List.init (String.length s) (String.get s)
let implode l = String.of_seq (List.to_seq l)

let read_file f = In_channel.with_open_bin f In_channel.input_all

let () =
  let files = List.tl (Array.to_list Sys.argv) in
  if files = [] then (prerr_endline "Usage: vnnlib_parser_runner FILE..."; exit 2);
  let failed = ref 0 in
  List.iter (fun f ->
      match parse_query (explode (read_file f)) with
      | Ok (VNNLibQuery (_, nets, asserts)) ->
          Printf.printf "OK      %s  networks=%d assertions=%d\n" f
            (List.length nets) (List.length asserts)
      | LexFail (LexError (pos, msg)) ->
          incr failed; Printf.printf "LEX     %s  at character %d: %s\n" f pos (implode msg)
      | ParseFail -> incr failed; Printf.printf "PARSE   %s\n" f
      | Timeout -> incr failed; Printf.printf "TIMEOUT %s\n" f)
    files;
  exit (if !failed = 0 then 0 else 1)

(* Completeness check (C2: spec => exec) for the outward-rounded conservative
   hot-pixel filter `b64_passes_through_hot_pixel_exec` (proved complete in
   PassesThrough_b64_executable.v: b64_passes_through_complete_exec).

   - Exact spec via Zarith Q; exec = extracted `b64_passes_through_hot_pixel_exec`.
   - False negatives (spec=true && exec=false) are completeness violations and
     fail the test (exit 1).
   - False positives (exec=true && spec=false) are allowed by design (a few ulps
     of outward rounding).
   - `b64_passes_through_hot_pixel_compute` is kept only as the known C2
     counterexample on the `c2_false` corner-touch witness
     (PassesThrough_b64_c2_counterexample.v). *)
open Extracted

let qle = Q.leq and qeq = Q.equal
let qmin a b = if Q.leq a b then a else b
let qmax a b = if Q.leq a b then b else a
let q0 = Q.zero and q1 = Q.one and qhalf = Q.of_ints 1 2 and qf = Q.of_float

let lb_inslab c0 c1 lo hi =
  if qeq c1 c0 then (qle lo c0 && qle c0 hi) else true

let lb_tlo c0 c1 lo hi =
  if qeq c1 c0 then q0
  else qmin (Q.div (Q.sub lo c0) (Q.sub c1 c0)) (Q.div (Q.sub hi c0) (Q.sub c1 c0))

let lb_thi c0 c1 lo hi =
  if qeq c1 c0 then q1
  else qmax (Q.div (Q.sub lo c0) (Q.sub c1 c0)) (Q.div (Q.sub hi c0) (Q.sub c1 c0))

let touch x0 y0 x1 y1 cx cy =
  let xlo = Q.sub cx qhalf and xhi = Q.add cx qhalf
  and ylo = Q.sub cy qhalf and yhi = Q.add cy qhalf in
  lb_inslab x0 x1 xlo xhi && lb_inslab y0 y1 ylo yhi
  && qle (qmax q0 (qmax (lb_tlo x0 x1 xlo xhi) (lb_tlo y0 y1 ylo yhi)))
         (qmin q1 (qmin (lb_thi x0 x1 xlo xhi) (lb_thi y0 y1 ylo yhi)))

let rhe x =
  let f = Float.floor x in
  let d = x -. f in
  if d < 0.5 then f
  else if d > 0.5 then f +. 1.0
  else if Float.rem f 2.0 = 0.0 then f else f +. 1.0

let t a0x a0y a1x a1y cx cy =
  touch (qf a0x) (qf a0y) (qf a1x) (qf a1y) (qf cx) (qf cy)

let spec p0 p1 (c : bPoint) =
  t p0.bx p0.by_ p1.bx p1.by_ c.bx c.by_
  && t (rhe p0.bx) (rhe p0.by_) (rhe p1.bx) (rhe p1.by_) c.bx c.by_

let grid = [| -1.5; -1.; -0.5; 0.; 0.5; 1.; 1.5; 2. |]

let () =
  (* 1. Concrete c2_false witness (PassesThrough_b64_c2_counterexample.v):
        P0 = (-0x1.ad7d2652adcf4p+1,  0x1.86d996d4a2000p+0)
        P1 = ( 0x1.f57d2652adcf4p+4, -0x1.0b6ccb6a51000p+4)
        C  = (1.0, 0.0)
        Exact touch at lower-left corner K = (0.5, -0.5), t = 1/9. *)
  let c2_p0 = { bx = -0x1.ad7d2652adcf4p+1; by_ =  0x1.86d996d4a2000p+0 } in
  let c2_p1 = { bx =  0x1.f57d2652adcf4p+4; by_ = -0x1.0b6ccb6a51000p+4 } in
  let c2_c  = { bx =  1.0;                 by_ =  0.0 } in
  let w_spec = spec c2_p0 c2_p1 c2_c in
  let w_comp = b64_passes_through_hot_pixel_compute c2_p0 c2_p1 c2_c in
  let w_exec = b64_passes_through_hot_pixel_exec c2_p0 c2_p1 c2_c in
  Printf.printf "c2_false witness: spec=%b  compute=%b (known C2 counterexample)  exec=%b
"
    w_spec w_comp w_exec;
  if not w_spec then (prerr_endline "FAIL: c2_false witness expected spec=true"; exit 1);
  if w_comp then (prerr_endline "FAIL: c2_false witness expected compute=false"; exit 1);
  if not w_exec then (prerr_endline "FAIL: c2_false witness expected exec=true"; exit 1);

  (* 2. Exhaustive half-integer sweep (exact corner/edge tangencies). *)
  let fn = ref 0 and fp = ref 0 and exfn = ref None and exfp = ref None and total = ref 0 in
  let cs = [| 0.; 1.; -1. |] in
  Array.iter (fun cx -> Array.iter (fun cy ->
    let c = { bx = cx; by_ = cy } in
    Array.iter (fun a -> Array.iter (fun b -> Array.iter (fun d -> Array.iter (fun e ->
      let p0 = { bx = a; by_ = b } and p1 = { bx = d; by_ = e } in
      incr total;
      let ex = b64_passes_through_hot_pixel_exec p0 p1 c and sp = spec p0 p1 c in
      if sp && not ex then (incr fn; if !exfn = None then exfn := Some (p0, p1, c));
      if ex && not sp then (incr fp; if !exfp = None then exfp := Some (p0, p1, c))
    ) grid) grid) grid) grid) cs) cs;
  Printf.printf "exhaustive half-int cases=%d  exec_C2_viol(spec&&!exec)=%d  exec_fp(exec&&!spec)=%d
"
    !total !fn !fp;
  let pr nm = function
    | None -> ()
    | Some (p0, p1, c) ->
        Printf.printf "  %s: P0=(%g,%g) P1=(%g,%g) C=(%g,%g)
"
          nm p0.bx p0.by_ p1.bx p1.by_ c.bx c.by_ in
  pr "C2 viol (spec&&!exec)" !exfn;
  pr "first fp (exec&&!spec)" !exfp;
  if !fn <> 0 then exit 1;

  (* 3. Targeted exact-corner hits (P1 = -8*P0 + 9*K, t = 1/9) where _compute
        frequently drops corner touches; verify _exec has zero false negatives. *)
  let rng = Random.State.make [| 20261108 |] in
  let t_total = ref 0 and t_spec = ref 0 and t_comp_fn = ref 0 and t_exec_fn = ref 0 and t_exec_fp = ref 0 in
  let c = { bx = 1.0; by_ = 0.0 } in
  let kx = 0.5 and ky = -0.5 in
  for _ = 1 to 20000 do
    let x0 = -. (1.0 +. Random.State.float rng 8.0) in
    let y0 = 0.5 +. Random.State.float rng 8.0 in
    let x1 = -8.0 *. x0 +. 9.0 *. kx in
    let y1 = -8.0 *. y0 +. 9.0 *. ky in
    let p0 = { bx = x0; by_ = y0 } and p1 = { bx = x1; by_ = y1 } in
    incr t_total;
    let sp = spec p0 p1 c in
    let cp = b64_passes_through_hot_pixel_compute p0 p1 c in
    let ex = b64_passes_through_hot_pixel_exec p0 p1 c in
    if sp then incr t_spec;
    if sp && not cp then incr t_comp_fn;
    if sp && not ex then incr t_exec_fn;
    if ex && not sp then incr t_exec_fp
  done;
  Printf.printf "corner-hit cases=%d  spec_true=%d  compute_fn=%d  exec_fn=%d  exec_fp=%d
"
    !t_total !t_spec !t_comp_fn !t_exec_fn !t_exec_fp;
  if !t_exec_fn <> 0 then exit 1

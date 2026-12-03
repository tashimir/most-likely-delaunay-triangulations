-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullMachineExpr
import MostLikelyDelaunay.HullInputBits

namespace MostLikelyDelaunay.HullMachineTaylor
open LayoutCode RationalMachine SamplerLoop HullEdgePolynomial
open HullMachinePoly HullMachinePolyOps HullMachineExpr HullMachineFold
open MvPolynomial FaceCost RationalClearanceBits
open HullQuadraticMoments (Poly Index)

abbrev TS := Edge×ℕ×LPoly×List Key×ℕ×ℚ×LPoly×LPoly

private def oneEntry : Op (ℕ×Key) (Key×ℚ) :=
  snd.pair (Op.test keyInject snd (konst ((0,0,0,0,0):Key)) (konst 1) (konst 0))

def oneOp : Op (List Key) LPoly := ((konst (0:ℕ)).pair var).comp oneEntry.mapE

theorem oneOp_val (ks : List Key) :
    oneOp.val ks=ks.map fun k=>(k,if k=(0,0,0,0,0) then (1:ℚ) else 0) := rfl

private def six : Op ℕ ℕ := ((var.add var).add (var.add var)).add (var.add var)

private theorem six_val (k : ℕ) : six.val k=6*k := by
  change k+k+(k+k)+(k+k)=6*k
  ring

def init : Op (Edge×ℕ×ℕ) TS :=
  let e : Op (Edge×ℕ×ℕ) Edge:=fst
  let R : Op (Edge×ℕ×ℕ) ℕ:=snd.L
  let ks : Op (Edge×ℕ×ℕ) (List Key):=(snd.R.comp six).comp boxOp
  let one:=ks.comp oneOp
  e.pair (R.pair (((e.pair R).comp argOp).pair (ks.pair ((konst 0).pair ((konst 1).pair (one.pair one))))))

def step : Op TS TS :=
  let e : Op TS Edge:=fst
  let R : Op TS ℕ:=snd.L
  let aL : Op TS LPoly:=snd.R.L
  let ks : Op TS (List Key):=snd.R.R.L
  let i : Op TS ℕ:=snd.R.R.R.L
  let c : Op TS ℚ:=snd.R.R.R.R.L
  let pw : Op TS LPoly:=snd.R.R.R.R.R.L
  let sm : Op TS LPoly:=snd.R.R.R.R.R.R
  let pw':=(ks.pair (pw.pair aL)).comp mulLOp
  let c':=divQ c ((i.add (konst 1)).comp rational)
  let env : Op TS (LPoly×ℚ×LPoly):=sm.pair (c'.pair pw')
  let entryNew : Op ((LPoly×ℚ×LPoly)×Key) (Key×ℚ):=
    snd.pair (add ((snd.pair fst.L).comp entryOp) (mul fst.R.L ((snd.pair fst.R.R).comp entryOp)))
  let sm':=(env.pair ks).comp entryNew.mapE
  e.pair (R.pair (aL.pair (ks.pair ((i.add (konst 1)).pair (c'.pair (pw'.pair sm'))))))

def entryV (l : LPoly) (k : Key) : ℚ := (l.map fun t=>if t.1=k then t.2 else 0).sum

theorem entryV_eq (l : LPoly) (k : Key) : entryV l k=(toPoly l).coeff (idx k) := by
  rw [coeff_toPoly,entryV]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [idx_injective.eq_iff]

theorem step_val (e : Edge) (R : ℕ) (aL : LPoly) (ks : List Key) (i : ℕ) (c : ℚ) (pw sm : LPoly) :
    step.val (e,R,aL,ks,i,c,pw,sm)=
      (e,R,aL,ks,i+1,c/((i+1:ℕ):ℚ),mulL ks pw aL,
        ks.map fun k=>(k,entryV sm k+c/((i+1:ℕ):ℚ)*entryV (mulL ks pw aL) k)) := by
  change (e,R,aL,ks,i+1,c/((i+1:ℕ):ℚ),mulLOp.val (ks,pw,aL),
    ks.map fun k=>(k,entryOp.val (k,sm)+c/((i+1:ℕ):ℚ)*entryOp.val (k,mulLOp.val (ks,pw,aL))))=_
  simp only [mulLOp_val,entryOp_val,entryV]

noncomputable abbrev A (e : Edge) (R : ℕ) : Poly := (arg e R).poly

theorem deg_A (e : Edge) (R : ℕ) : (A e R).totalDegree≤6 :=
  (Expression.degree_bound (arg e R)).trans (le_of_eq rfl)

theorem deg_pow (e : Edge) (R i : ℕ) : ((A e R)^i).totalDegree≤6*i :=
  (totalDegree_pow _ i).trans (by rw [mul_comm];exact Nat.mul_le_mul_right i (deg_A e R))

theorem deg_taylor (e : Edge) (R i : ℕ) : (taylor (A e R) i).totalDegree≤6*i := by
  apply totalDegree_finsetSum_le
  intro j hj
  have hj' : j ≤ i := by simpa [Nat.lt_succ_iff] using hj
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact (deg_pow e R j).trans (by omega)

noncomputable def state (e : Edge) (R k i : ℕ) : TS :=
  (e,R,exprL (arg e R),box (6*k),i,1/(i.factorial:ℚ),dense (box (6*k)) ((A e R)^i),
    dense (box (6*k)) (taylor (A e R) i))

private theorem dense_entry {k : ℕ} {P : Poly} (deg : P.totalDegree≤6*k) (key : Key) :
    entryV (dense (box (6*k)) P) key=P.coeff (idx key) := by
  rw [entryV_eq,toPoly_dense (box_nodup _) (covers_box deg)]

theorem init_val (e : Edge) (R k : ℕ) : init.val (e,R,k)=state e R k 0 := by
  have one : oneOp.val (box (6*k))=dense (box (6*k)) 1 := by
    rw [oneOp_val]
    apply List.map_congr_left
    intro key _
    rw [coeff_one]
    have iff : (0:Index)=idx key ↔ key=(0,0,0,0,0) := by
      rw [←idx_zero,eq_comm,idx_injective.eq_iff]
    by_cases h : key=(0,0,0,0,0)
    · simp [h,idx_zero]
    · have h' : ¬(0:Index)=idx key := fun z=>h (iff.mp z)
      simp only [h,h',↓reduceIte]
  change (e,R,argOp.val (e,R),boxOp.val (six.val k),0,1,oneOp.val (boxOp.val (six.val k)),
    oneOp.val (boxOp.val (six.val k)))=_
  rw [six_val,boxOp_val,argOp_val,one]
  simp [state,taylor]

theorem step_state (e : Edge) (R k i : ℕ) (hi : i+1≤k) :
    step.val (state e R k i)=state e R k (i+1) := by
  have pw : mulL (box (6*k)) (dense (box (6*k)) ((A e R)^i)) (exprL (arg e R))=
      dense (box (6*k)) ((A e R)^(i+1)) := by
    rw [mulL_dense,toPoly_dense (box_nodup _) (covers_box ((deg_pow e R i).trans (by omega))),
      toPoly_exprL,pow_succ]
  unfold state
  rw [step_val,pw]
  have fac : 1/(i.factorial:ℚ)/((i+1:ℕ):ℚ)=1/((i+1).factorial:ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [fac]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
    (Prod.ext rfl ?_))))))
  apply List.map_congr_left
  intro key _
  refine Prod.ext rfl ?_
  change entryV _ key+_*entryV _ key=(taylor (A e R) (i+1)).coeff (idx key)
  rw [dense_entry ((deg_taylor e R i).trans (by omega)),dense_entry ((deg_pow e R (i+1)).trans (by omega))]
  have tay : taylor (A e R) (i+1)=taylor (A e R) i+C (((i+1).factorial:ℚ)⁻¹)*A e R^(i+1) :=
    Finset.sum_range_succ (fun j=>C ((j.factorial:ℚ)⁻¹)*A e R^j) (i+1)
  rw [tay]
  change _=(taylor (A e R) i).coeff (idx key)+(C (((i+1).factorial:ℚ)⁻¹)*A e R^(i+1)).coeff (idx key)
  rw [coeff_C_mul]
  ring

theorem iterate_state (e : Edge) (R k i : ℕ) (hi : i≤k) :
    step.val^[i] (init.val (e,R,k))=state e R k i := by
  induction i with
  | zero=>exact init_val e R k
  | succ i ih=>rw [Function.iterate_succ_apply',ih (by omega),step_state e R k i hi]

end MostLikelyDelaunay.HullMachineTaylor

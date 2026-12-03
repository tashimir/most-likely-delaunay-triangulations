-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullShiftsBisect
import MostLikelyDelaunay.HullShiftsOdds

namespace MostLikelyDelaunay.HullShifts
open TMCall LayoutCode RationalMachine BinaryOps
open HullEdgePolynomial HullShiftsBisect HullShiftsOdds

attribute [local irreducible] shiftOp openingOp

def shiftTargetOp : Op OI ℚ :=
  let q : Op OI ℕ:=snd.R.R.R
  let odds:=(fst.pair (snd.L.pair (snd.R.L.pair (snd.R.R.L.pair (q.add (konst 1)))))).comp openingOp
  (odds.pair (q.add (konst 1))).comp shiftOp

theorem shiftTargetOp_val (Bq ℓ : ℚ) (T a : N) (q : ℕ) :
    shiftTargetOp.val (Bq,ℓ,T,a,q)=
      HullTargetsShift.shiftQ (HullTargetsOdds.openingQ Bq ℓ T.n a.n (q+1)) (q+1) := by
  change shiftOp.val (openingOp.val (Bq,ℓ,T,a,q+1),q+1)=_
  rw [openingOp_val,shiftOp_val]

theorem shiftTargetOp_probe (m q : ℕ) (ℓ : ℚ) (T a : ℕ) :
    shiftTargetOp.val (HullTargets.probe m q,ℓ,N.mk T,N.mk a,q)=
      HullTargets.shift m q ℓ T a :=
  shiftTargetOp_val ..

attribute [local irreducible] shiftTargetOp

abbrev SI := (ℚ×ℚ×N×ℕ)×List N

def shiftsOp : Op SI (List ℚ) :=
  let item : Op ((ℚ×ℚ×N×ℕ)×N) ℚ:=
    (fst.L.pair (fst.R.L.pair (fst.R.R.L.pair (snd.pair fst.R.R.R)))).comp shiftTargetOp
  item.mapE

theorem shiftsOp_val (Bq ℓ : ℚ) (T : N) (q : ℕ) (a : List N) :
    shiftsOp.val ((Bq,ℓ,T,q),a)=a.map fun x=>
      HullTargetsShift.shiftQ (HullTargetsOdds.openingQ Bq ℓ T.n x.n (q+1)) (q+1) := by
  change a.map (fun x=>shiftTargetOp.val (Bq,ℓ,T,x,q))=_
  simp only [shiftTargetOp_val]

theorem shiftsOp_shifts (a : List ℕ) (T q : ℕ) (ℓ : ℚ) :
    shiftsOp.val ((HullTargets.probe a.length q,ℓ,N.mk T,q),a.map N.mk)=
      HullTargets.shifts a T q ℓ := by
  rw [shiftsOp_val,List.map_map]
  unfold HullTargets.shifts
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_range,Function.comp_apply]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
    rfl

theorem op_halts {α β : Type} [Rep α] [Rep β] (op : Op α β) :
    ∃ (R : Routine) (C d : ℕ), ∀ x : α,
      GridTheorem.Halted R (enc x) (C*((enc x).length+1)^d) (enc (op.val x)) := by
  obtain ⟨C,d,time⟩:=CellHalting.polynomial_steps op.tm
  refine ⟨CellHalting.routine op.tm,C,d,fun x=>?_⟩
  obtain ⟨n,last,hn,path,halt,out⟩:=time (enc x) []
  exact ⟨n,last,by simpa using hn,path,halt,out.trans (op.run x)⟩

theorem shift_halts : ∃ (R : Routine) (C d : ℕ), ∀ (p : ℚ) (q : ℕ),
    GridTheorem.Halted R (enc (p,q)) (C*((enc (p,q)).length+1)^d)
      (enc (HullTargetsShift.shiftQ p q)) := by
  obtain ⟨R,C,d,h⟩:=op_halts shiftOp
  exact ⟨R,C,d,fun p q=>by have t:=h (p,q);rwa [shiftOp_val] at t⟩

theorem opening_halts : ∃ (R : Routine) (C d : ℕ), ∀ (Bq ℓ : ℚ) (T a : N) (q : ℕ),
    GridTheorem.Halted R (enc (Bq,ℓ,T,a,q)) (C*((enc (Bq,ℓ,T,a,q)).length+1)^d)
      (enc (HullTargetsOdds.openingQ Bq ℓ T.n a.n q)) := by
  obtain ⟨R,C,d,h⟩:=op_halts openingOp
  exact ⟨R,C,d,fun Bq ℓ T a q=>by have t:=h (Bq,ℓ,T,a,q);rwa [openingOp_val] at t⟩

theorem shifts_halts : ∃ (R : Routine) (C d : ℕ), ∀ (a : List ℕ) (T q : ℕ) (ℓ : ℚ),
    let w:=enc ((HullTargets.probe a.length q,ℓ,N.mk T,q),a.map N.mk)
    GridTheorem.Halted R w (C*(w.length+1)^d)
      (enc (HullTargets.shifts a T q ℓ)) := by
  obtain ⟨R,C,d,h⟩:=op_halts shiftsOp
  exact ⟨R,C,d,fun a T q ℓ=>by
    have t:=h ((HullTargets.probe a.length q,ℓ,N.mk T,q),a.map N.mk)
    rwa [shiftsOp_shifts] at t⟩

theorem itemScale_halts : ∃ (R : Routine) (C d : ℕ), ∀ (e : Edge) (n U m : ℕ) (A a : N),
    GridTheorem.Halted R (enc (e,n,U,m,A,a)) (C*((enc (e,n,U,m,A,a)).length+1)^d)
      (enc (HullItemScale.result e n U m A.n a.n)) := by
  obtain ⟨R,C,d,h⟩:=op_halts itemScaleOp
  exact ⟨R,C,d,fun e n U m A a=>by have t:=h (e,n,U,m,A,a);rwa [itemScaleOp_val] at t⟩

end MostLikelyDelaunay.HullShifts

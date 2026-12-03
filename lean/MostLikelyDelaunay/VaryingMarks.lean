-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.VaryingNearTie
import MostLikelyDelaunay.GeometryFieldCost

namespace MostLikelyDelaunay.VaryingMarks
open GeometryFieldCost GeometryFields GeometryLabels CellRealization
open GridCurves RationalClearanceBits

def shift (marks : List Mark) (p : Point) : Point :=lookup (marks.map (fun a=>row a.1 a.2)) p

theorem alternatives (marks : List Mark) (p : Point) :
    shift marks p=0 ∨ ∃ c f,(c,f)∈marks ∧ site c 3=p ∧ shift marks p=f • rayQ c 3 :=by
  let rows:=marks.map (fun a=>row a.1 a.2)
  cases h : rows.find? (fun r=>decide (p=r.1)) with
  | none =>
    exact Or.inl (by change ((rows.find? _).map Prod.snd).getD (0,0)=_;rw [h];rfl)
  | some x =>
    obtain ⟨⟨c,f⟩,mem,rfl⟩:=List.mem_map.mp (show x∈marks.map _ from List.mem_of_find?_eq_some h)
    have eqn:=of_decide_eq_true (List.find?_some (p:=fun r : Row=>decide (p=r.1)) h)
    refine Or.inr ⟨c,f,mem,eqn.symm,?_⟩
    change ((rows.find? _).map Prod.snd).getD (0,0)=_
    rw [h]
    rfl

theorem actual (marks : List Mark) (p : Point) (c : Cell) (f : ℚ)
    (mem : (c,f)∈marks) (key : site c 3=p)
    (unique : ∀ d g,(d,g)∈marks → site d 3=p → (d,g)=(c,f)) :
    shift marks p=f • rayQ c 3 :=by
  let rows:=marks.map (fun a=>row a.1 a.2)
  cases h : rows.find? (fun r=>decide (p=r.1)) with
  | none =>
    have no:=(List.find?_eq_none.mp h) (row c f) (List.mem_map.mpr ⟨(c,f),mem,rfl⟩)
    exact False.elim (no (decide_eq_true key.symm))
  | some x =>
    obtain ⟨⟨d,g⟩,inList,rfl⟩:=List.mem_map.mp (show x∈marks.map _ from List.mem_of_find?_eq_some h)
    have same:=unique d g inList (of_decide_eq_true (List.find?_some (p:=fun r : Row=>decide (p=r.1)) h)).symm
    cases same
    change ((rows.find? _).map Prod.snd).getD (0,0)=_
    rw [h]
    rfl

theorem size (marks : List Mark) (p : Point) {B : ℕ} (bp : pointBound p B)
    (fields : ∀ m∈marks,bounded m.2 B) : pointBound (shift marks p) (3*B+2) :=by
  rcases alternatives marks p with zero|⟨c,f,mem,rfl,eqn⟩
  · rw [zero]
    have z:=CompletionBudget.bounded_mono (show bounded (0:ℚ) 0 by unfold bounded;decide +kernel) (Nat.zero_le (3*B+2))
    exact ⟨z,z⟩
  · rw [eqn]
    let p:=site c 3
    let o : ℤ×ℤ:=(2*c.pos.1,2*c.pos.2)
    have oe:((o.1:ℚ),(o.2:ℚ))=centre c.pos :=by simp [o,centre]
    have unit:=vertices_unit c (x:=p) (List.getElem_mem ..)
    change (p.1-(centre c.pos).1)^2+(p.2-(centre c.pos).2)^2=1 at unit
    have arr : |(centre c.pos).1-p.1|≤1 ∧ |(centre c.pos).2-p.2|≤1 :=by
      constructor <;> rw [abs_le] <;> constructor <;>
        nlinarith only [unit,sq_nonneg (p.1-(centre c.pos).1),sq_nonneg (p.2-(centre c.pos).2)]
    have nb : bounded (-f) B :=by simpa only [bounded,RationalClearance.height,Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,Int.natAbs_neg] using fields _ mem
    have h:=WidthCoordinates.field_offset p o bp nb
      (by simpa only [o,centre,Int.cast_mul,Int.cast_ofNat] using arr)
    simpa only [oe,neg_smul,←smul_neg,neg_sub,rayQ,p] using h

theorem radius (marks : List Mark) (p : Point)
    (fields : ∀ m∈marks,|m.2|<1/2) : ‖complexOf (shift marks p)‖<1/2 :=by
  rcases alternatives marks p with zero|⟨c,f,mem,rfl,eqn⟩
  · rw [zero,show complexOf 0=(0:ℂ) by apply Complex.ext <;> norm_num [complexOf]]
    norm_num
  · rw [eqn]
    have ray : ‖complexOf (rayQ c 3)‖=1 :=by
      simpa [complexOf,rayQ,GeometryRays.ray] using VaryingNearTie.ray_unit c 3
    have mul:complexOf (f • rayQ c 3)=(f:ℝ) • complexOf (rayQ c 3) :=by
      apply Complex.ext <;> simp [complexOf,smul_eq_mul]
    rw [mul,norm_smul,ray,mul_one,Real.norm_eq_abs]
    have small : |f| < 1/2 :=fields (c,f) mem
    have h : |f| * 2<1 := (lt_div_iff₀ (by norm_num)).mp small
    apply (lt_div_iff₀ (by norm_num)).mpr
    exact_mod_cast h

end MostLikelyDelaunay.VaryingMarks

-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.GaussianFourGeometry

namespace MostLikelyDelaunay.CountingFaces
open IncirclePolynomial StabilityFaces StabilityGeneric LocalFaces
noncomputable section

private theorem distinct_side {n} (p : Fin n→Point) (h : NoCocircular p)
    {a b c d : Fin n} (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (cd : c≠d) (o : (0<area p a b c ↔ 0<area p a b d))
    (nc : area p a b c ≠ 0) (nd : area p a b d ≠ 0)
    (first : area p a b c*test p a b c d≤0) (second : area p a b d*test p a b d c≤0) : False := by
  have anti : test p a b d c= -test p a b c d := by unfold test incircle orient;ring
  have neq := h a b c d ab ac ad bc bd cd
  rw [anti] at second
  rw [mul_nonpos_iff] at first second
  grind

private theorem needed {n} (p : Fin n→Point) (S : Finset (Fin n)) (g : NoCollinear p)
    {a b c d : Fin n} (ab : a≠b) (ac : a≠c) (bc : b≠c) (dS : d∈S)
    (member : {a,b,c} ∈ labelledTriangles p S) : area p a b c*test p a b c d≤0 := by
  classical
  have sub : ({a,b,c}:Finset _)⊆S := Finset.mem_powerset.mp (Finset.mem_filter.mp member).1
  have ok := g a b c ab ac bc
  have face := (mem_triangle p S (sub (by simp)) (sub (by simp)) (sub (by simp)) ok).mp member
  exact (outside_iff _ _ _ _ (mul_self_pos.mpr ok)).mp (face.2.2.2.2 _ ⟨d,dS,rfl⟩)

private theorem triple {n} {p : Fin n→Point} {S : Finset (Fin n)}
    (F : {U // U∈labelledTriangles p S}) :
    ∃ a b c : S,a≠b ∧ a≠c ∧ b≠c ∧ F.val = {a.val,b.val,c.val} := by
  classical
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp F.property).1
  have size : F.val.card=3 := (Finset.mem_filter.mp F.property).2.1
  obtain ⟨a,b,c,ab,ac,bc,eqn⟩ := Finset.card_eq_three.mp size
  rw [eqn] at sub
  exact ⟨⟨a,sub (by simp)⟩,⟨b,sub (by simp)⟩,⟨c,sub (by simp)⟩,fun e=>ab (congrArg Subtype.val e),
    fun e=>ac (congrArg Subtype.val e),fun e=>bc (congrArg Subtype.val e),eqn⟩

theorem quadratic_bound {n} (p : Fin n→Point) (S : Finset (Fin n))
    (g : NoCollinear p) (h : NoCocircular p) : (labelledTriangles p S).card ≤ 2*S.card^2 := by
  classical
  let F := labelledTriangles p S
  choose a b c data using (triple (p:=p) (S:=S))
  let code (U : F) : S×S×Bool := (a U,b U,decide (0<area p (a U).val (b U).val (c U).val))
  have inj : Function.Injective code := by
    intro U V eqn
    have la : a U=a V := congrArg Prod.fst eqn
    have lb : b U=b V := congrArg (fun x => x.2.1) eqn
    have es := congrArg (fun x : S×S×Bool => x.2.2) eqn
    have sign : 0<area p (a U).val (b U).val (c U).val ↔ 0<area p (a V).val (b V).val (c V).val := by
      simpa [code] using (Bool.eq_iff_iff.mp es)
    rw [←la,←lb] at sign
    have u := data U
    have v := data V
    rw [←la,←lb] at v
    have third : c U=c V := by
      by_contra ne
      have cn : (c U).val≠(c V).val := fun e=>ne (Subtype.ext e)
      have ab : (a U).val≠(b U).val := fun e=>u.1 (Subtype.ext e)
      have ac : (a U).val≠(c U).val := fun e=>u.2.1 (Subtype.ext e)
      have ad : (a U).val≠(c V).val := fun e=>v.2.1 (Subtype.ext e)
      have bc : (b U).val≠(c U).val := fun e=>u.2.2.1 (Subtype.ext e)
      have bd : (b U).val≠(c V).val := fun e=>v.2.2.1 (Subtype.ext e)
      apply distinct_side p h ab ac ad bc bd cn sign (g _ _ _ ab ac bc) (g _ _ _ ab ad bd)
      · apply needed p S g ab ac bc (c V).property;rw [←u.2.2.2];exact U.property
      · apply needed p S g ab ad bd (c U).property;rw [←v.2.2.2];exact V.property
    exact Subtype.ext (by rw [u.2.2.2,v.2.2.2,third])
  have result := Fintype.card_le_of_injective code inj
  simpa [F,code, sq,mul_comm,mul_left_comm,mul_assoc] using result

theorem restrict {n} (p : Fin n→Point) {U S V : Finset (Fin n)} (sub : U⊆S) (s : S⊆V)
    (h : U∈labelledTriangles p V) : U∈labelledTriangles p S := by
  classical
  obtain ⟨_,size,z,r,eqn,empty⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,size,z,r,eqn,fun i hi=>empty i (s hi)⟩

end
end MostLikelyDelaunay.CountingFaces

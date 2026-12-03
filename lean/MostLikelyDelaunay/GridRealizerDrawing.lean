-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRealizerSeparation

namespace MostLikelyDelaunay.GridRealizer.Ranks

open RoutingInput PlaneLayoutGrid

variable {n m : ℕ} {g : Edges n m}

private theorem all_coords (r : Ranks g) {a b c d : Fin n} {s t : ℚ}
    (x : r.Q a b s 0=r.Q c d t 0) (y : r.Q a b s 1=r.Q c d t 1) :
    ∀ i, r.Q a b s i=r.Q c d t i := by
  intro i; fin_cases i
  · exact x
  · exact y
  · change r.Q a b s 2=r.Q c d t 2
    rw [Q_eq,Q_eq]; ring

theorem distinct (r : Ranks g) : Function.Injective (fun v => (r.coord v 0,r.coord v 1)) := by
  intro a b h
  by_contra ne
  apply r.projected_apart (r.singleton a) (r.singleton b) ne ne ne ne
    (s:=0) (t:=0) le_rfl (by norm_num) le_rfl (by norm_num)
  apply r.all_coords
  · simpa [Q,mix] using (congrArg (fun p : ℕ×ℕ => (p.1 : ℚ)) h)
  · simpa [Q,mix] using (congrArg (fun p : ℕ×ℕ => (p.2 : ℚ)) h)

private theorem swap (r : Ranks g) (a b : Fin n) (s : ℚ) (i : Fin 3) :
    r.Q b a (1-s) i=r.Q a b s i := by unfold Q mix; ring

private theorem ray_le (r : Ranks g) {a b c : Fin n} (ab : r.Separates a b) (ac : a≠c) (bc : b≠c)
    {s t : ℚ} (s0 : 0≤s) (st : s≤t) (tpos : 0<t)
    (same : ∀ i, r.Q a b s i=r.Q a c t i) : False := by
  apply r.projected_apart ab (r.singleton c) ac ac bc bc (s:=s/t) (t:=0)
    (div_nonneg s0 tpos.le) ((div_le_one tpos).mpr st) le_rfl (by norm_num)
  intro i
  have h := same i
  unfold Q mix at h ⊢
  simp only [sub_self,mul_zero,add_zero]
  field_simp [ne_of_gt tpos]
  linear_combination h

private theorem fan (r : Ranks g) {a b c : Fin n} (ab : r.Separates a b) (ac : r.Separates a c)
    (nab : a≠b) (nac : a≠c) (nbc : b≠c) {s t : ℚ} (s0 : 0≤s) (t0 : 0≤t)
    (same : ∀ i, r.Q a b s i=r.Q a c t i) : s=0 ∧ t=0 := by
  rcases le_total s t with st|ts
  · by_cases h : 0<t
    · exact False.elim (r.ray_le ab nac nbc s0 st h same)
    · constructor <;> linarith
  · by_cases h : 0<s
    · exact False.elim (r.ray_le ac nab nbc.symm t0 ts h (fun i => (same i).symm))
    · constructor <;> linarith

private theorem separation_swap (r : Ranks g) {a b : Fin n} (h : r.Separates a b) : r.Separates b a := by
  intro v h₁ h₂
  obtain ⟨i,h₃,h₄⟩ := h v h₂ h₁
  exact ⟨i,h₄,h₃⟩

theorem segments (r : Ranks g) {a b c d : Fin n} (ab : r.Separates a b) (cd : r.Separates c d)
    (nab : a≠b) (ncd : c≠d) (forward : ¬(a=c ∧ b=d)) (back : ¬(a=d ∧ b=c))
    {s t : ℚ} (s0 : 0≤s) (s1 : s≤1) (t0 : 0≤t) (t1 : t≤1)
    (x : r.Q a b s 0=r.Q c d t 0) (y : r.Q a b s 1=r.Q c d t 1) :
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  have h := r.all_coords x y
  by_cases hac : a=c
  · subst c
    obtain ⟨hs,ht⟩ := r.fan ab cd nab ncd (fun e => forward ⟨rfl,e⟩) s0 t0 h
    exact ⟨Or.inl hs,Or.inl ht⟩
  by_cases had : a=d
  · subst d
    obtain ⟨hs,ht⟩ := r.fan ab (r.separation_swap cd) nab ncd.symm (fun e => back ⟨rfl,e⟩)
      s0 (sub_nonneg.mpr t1) (fun i => (h i).trans (r.swap c a t i).symm)
    exact ⟨Or.inl hs,Or.inr (by linarith)⟩
  by_cases hbc : b=c
  · subst c
    obtain ⟨hs,ht⟩ := r.fan (r.separation_swap ab) cd nab.symm ncd (fun e => back ⟨e,rfl⟩)
      (sub_nonneg.mpr s1) t0 (fun i => (r.swap a b s i).trans (h i))
    exact ⟨Or.inr (by linarith),Or.inl ht⟩
  by_cases hbd : b=d
  · subst d
    obtain ⟨hs,ht⟩ := r.fan (r.separation_swap ab) (r.separation_swap cd) nab.symm ncd.symm
      (fun e => forward ⟨e,rfl⟩) (sub_nonneg.mpr s1) (sub_nonneg.mpr t1)
      (fun i => (r.swap a b s i).trans ((h i).trans (r.swap c b t i).symm))
    exact ⟨Or.inr (by linarith),Or.inr (by linarith)⟩
  exact False.elim (r.projected_apart ab cd hac had hbc hbd s0 s1 t0 t1 h)

def drawing (r : Ranks g) (noLoop : ∀ e, (g e).1≠(g e).2) : GridInput n m where
  g := g
  x v := r.coord v 0
  y v := r.coord v 1
  distinct := r.distinct
  loopless := noLoop

theorem plane (r : Ranks g) (noLoop : ∀ e, (g e).1≠(g e).2)
    (simple : ∀ a b, a≠b → (g a≠g b ∧ g a≠(g b).swap)) :
    meetsOnlyAtEnds (r.drawing noLoop) := by
  intro a b ne s t s0 s1 t0 t1 x y
  apply r.segments (fun _ => r.edge a) (fun _ => r.edge b) (noLoop a) (noLoop b) _ _ s0 s1 t0 t1 x y
  · intro ⟨h,k⟩; exact (simple a b ne).1 (Prod.ext h k)
  · intro ⟨h,k⟩; exact (simple a b ne).2 (Prod.ext h k)

end MostLikelyDelaunay.GridRealizer.Ranks

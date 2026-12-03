-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullCubature
import MostLikelyDelaunay.IncirclePolynomial

namespace MostLikelyDelaunay.HullCapIntegral

open MeasureTheory Set IncirclePolynomial HullCubature TaylorBounds

abbrev Input := Fin 4 → ℝ

structure Frame where
  offset : Point
  tangent : Point
  normal : Point
  length : ℝ
  scale : ℝ
  shift : ℝ

noncomputable def height (R : ℕ) (x : Input) : ℝ := R*x 0

noncomputable def lateral (R : ℕ) (x : Input) : ℝ := R*(2*x 1-1)

noncomputable def loc (a e n ℓ s : ℝ) (R : ℕ) (x : Input) : ℝ :=
  a+(1-x 2)*ℓ*(x 3-1/2)*e+x 2*s*(height R x*n+lateral R x*e)

noncomputable def exponent (F : Frame) (R : ℕ) (x : Input) : ℝ :=
  ((height R x-F.shift)^2+(lateral R x)^2+
   (loc F.offset.1 F.tangent.1 F.normal.1 F.length F.scale R x)^2+
   (loc F.offset.2 F.tangent.2 F.normal.2 F.length F.scale R x)^2)/2

noncomputable def prefactor (F : Frame) (R : ℕ) (normalizer : ℝ) (x : Input) : ℝ :=
  2*(R:ℝ)^2*normalizer*F.length*F.scale*height R x*(1-x 2)

def budget (U R q : ℕ) := 16*(U+R+q+1)^4

private theorem bounds_coord (x : Input) (h : ∀i, x i∈Icc (0:ℝ) 1) (R : ℕ) :
    |height R x| ≤ R ∧ |lateral R x| ≤ R ∧ |1-x 2|≤1 ∧ |x 3-1/2|≤1 ∧ |x 2|≤1 := by
  have aux : |2*x 1-1|≤1 := abs_le.mpr ⟨by linarith [(h 1).1],by linarith [(h 1).2]⟩
  have lat := mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (α:=ℝ) R)
  simp only [height,lateral,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) R),abs_of_nonneg (h 0).1,abs_of_nonneg (h 2).1]
  exact ⟨by simpa using (mul_le_mul_of_nonneg_left (h 0).2 (Nat.cast_nonneg (α:=ℝ) R)),
    by simpa using lat,abs_le.mpr ⟨by linarith [(h 2).2],by linarith [(h 2).1]⟩,
    abs_le.mpr ⟨by linarith [(h 3).1],by linarith [(h 3).2]⟩,(h 2).2⟩

private theorem bound_loc {a e n ℓ s : ℝ} {U R : ℕ} {x : Input}
    (hx : ∀i,x i∈Icc (0:ℝ) 1) (ha : |a|≤U) (he : |e|≤1) (hn : |n|≤1)
    (hl : |ℓ|≤U) (hs : |s|≤1) : |loc a e n ℓ s R x| ≤ 2*(U:ℝ)+2*R := by
  obtain ⟨hh,hv,ht,hy,ht'⟩ := bounds_coord x hx R
  have base : |(1-x 2)*ℓ*(x 3-1/2)*e| ≤ U := by
    simp only [abs_mul]
    calc
      _ ≤ 1*(U:ℝ)*1*1 := by gcongr
      _ = _ := by ring
  have brush : |height R x*n+lateral R x*e| ≤ 2*R := by
    calc
      _ ≤ |height R x| *|n|+|lateral R x| *|e| := by simpa only [abs_mul] using (abs_add_le (height R x*n) (lateral R x*e))
      _ ≤ (R:ℝ)*1+R*1 := by gcongr
      _ = _ := by ring
  have tip : |x 2*s*(height R x*n+lateral R x*e)| ≤ 2*R := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*1*(2*(R:ℝ)) := by gcongr
      _ = _ := by ring
  unfold loc
  calc
    _ ≤ (|a|+|(1-x 2)*ℓ*(x 3-1/2)*e|)+|x 2*s*(height R x*n+lateral R x*e)| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ _ := by linarith

structure Bounds (F : Frame) (U : ℕ) : Prop where
  offX : |F.offset.1|≤U
  offY : |F.offset.2|≤U
  tanX : |F.tangent.1|≤1
  tanY : |F.tangent.2|≤1
  normX : |F.normal.1|≤1
  normY : |F.normal.2|≤1
  length : |F.length|≤U
  scale : |F.scale|≤1
  shift : |F.shift|≤1

private theorem limits (F : Frame) {U : ℕ} (b : Bounds F U) (R q : ℕ)
    {c : ℝ} (hc : |c|≤1) (x : Input) (h : ∀i,x i∈Icc (0:ℝ) 1) :
    exponent F R x∈Icc 0 ((budget U R q:ℝ)^2/2) ∧
    |prefactor F R c x|≤budget U R q := by
  let A := U+R+q+1
  have a1 : (1:ℝ) ≤ A := by exact_mod_cast (show 1≤A by dsimp [A]; omega)
  have ur : (U:ℝ)+R+1 ≤ A := by exact_mod_cast (show U+R+1≤A by dsimp [A]; omega)
  have u0 := Nat.cast_nonneg (α:=ℝ) U
  have r0 := Nat.cast_nonneg (α:=ℝ) R
  have ha : (A:ℝ) ≤ A^4 := by
    simpa using (pow_le_pow_right₀ a1 (show 1≤4 by decide))
  have kb : (budget U R q:ℝ)=16*(A:ℝ)^4 := by simp [budget,A]
  have unit : 4*(A:ℝ)≤budget U R q := by rw [kb]; linarith
  have sqBound := mul_self_le_mul_self (show (0:ℝ)≤4*A by positivity) unit
  have l1:=bound_loc (R:=R) h b.offX b.tanX b.normX b.length b.scale
  have l2:=bound_loc (R:=R) h b.offY b.tanY b.normY b.length b.scale
  obtain ⟨hh,hv,ht,_,_⟩:=bounds_coord x h R
  have hd : |height R x-F.shift|≤A := (abs_sub _ _).trans ((add_le_add hh b.shift).trans (by linarith))
  have sq {z r : ℝ} (leq : |z| ≤ r) : z^2≤r^2 := sq_le_sq' (abs_le.mp leq).1 (abs_le.mp leq).2
  have sv := sq (hv.trans (show (R:ℝ)≤A by linarith))
  have sl1 := sq (l1.trans (show 2*(U:ℝ)+2*R≤2*A by linarith))
  have sl2 := sq (l2.trans (show 2*(U:ℝ)+2*R≤2*A by linarith))
  refine ⟨⟨by unfold exponent; positivity,?_⟩,?_⟩
  · unfold exponent; nlinarith only [sqBound,sl1,sl2,sv,sq hd]
  · unfold prefactor; simp only [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) R),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    rw [kb]
    calc
      _ ≤ 2*(A:ℝ)^2*1*A*1*A*1 := by gcongr <;> first | (dsimp [A]; omega) | linarith [b.length,b.scale]
      _ ≤ _ := by nlinarith [show 0≤(A:ℝ)^4 by positivity]

private theorem box_restrict : box =
    (Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ))).restrict
      (univ.pi fun _ : Fin 4 => Icc (0:ℝ) 1) :=
  (Measure.restrict_pi_pi ..).symm

private theorem integral_of_cont {f : Input → ℝ} (h : Continuous f) : Integrable f box := by
  rw [box_restrict]
  exact h.continuousOn.integrableOn_compact (isCompact_univ_pi (fun _=>isCompact_Icc))

theorem truncated_cap_error (F : Frame) {U : ℕ} (b : Bounds F U) (R q : ℕ)
    (c : ℝ) (hc : |c|≤1) :
    |(∫ x,prefactor F R c x*Real.exp (-exponent F R x) ∂box) -
      ∫ x,prefactor F R c x*partialExp (degree (budget U R q)) (-exponent F R x) ∂box|
      ≤ 1/(2:ℝ)^q := by
  have inBox : ∀ᵐ x ∂box,∀ i,x i∈Icc (0:ℝ) 1 := by
    rw [box_restrict]
    exact (ae_restrict_mem (MeasurableSet.univ_pi (fun _=>measurableSet_Icc))).mono (fun x h i=>h i (mem_univ i))
  have both:=inBox.mono (fun x h=>limits F b R q hc x h)
  have cap : q≤budget U R q := by
    have h : q≤U+R+q+1 := by omega
    have pow := Nat.le_self_pow (show 4≠0 by decide) (U+R+q+1)
    unfold budget; omega
  apply integrated_error _ _ cap (both.mono fun _ h=>h.1) (both.mono fun _ h=>h.2)
  · apply integral_of_cont; unfold prefactor exponent loc height lateral; fun_prop
  · apply integral_of_cont; unfold prefactor exponent loc height lateral partialExp; fun_prop

end MostLikelyDelaunay.HullCapIntegral

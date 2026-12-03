-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GenericPlacement

namespace MostLikelyDelaunay.GenericCentres

open GridCurves GenericPosition

def rescale (σ : ℚ) (p : Point) : Point := (p.1/σ,p.2/σ)

theorem injective {σ : ℚ} (hs : σ ≠ 0) : Function.Injective (rescale σ) := by
  intro p q eq
  exact Prod.ext ((div_left_inj' hs).mp (congrArg Prod.fst eq))
    ((div_left_inj' hs).mp (congrArg Prod.snd eq))

theorem orientation (σ : ℚ) (a b c : Point) :
    orient (rescale σ a) (rescale σ b) (rescale σ c) = orient a b c / σ^2 := by
  simp only [orient,rescale,div_eq_mul_inv]; ring

theorem circle (σ : ℚ) (a b c d : Point) :
    incircle (rescale σ a) (rescale σ b) (rescale σ c) (rescale σ d) = incircle a b c d / σ^4 := by
  simp only [incircle,normSq,orient,rescale,div_eq_mul_inv]; ring

theorem general_rescale (S : Finset Point) (h : general S) {σ : ℚ} (hs : σ ≠ 0) :
    general (S.image (rescale σ)) := by
  constructor
  · intro a ha b hb c hc ab ac bc
    obtain ⟨a₀,ha₀,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀,hb₀,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c₀,hc₀,rfl⟩ := Finset.mem_image.mp hc
    rw [orientation]
    exact div_ne_zero (h.1 a₀ ha₀ b₀ hb₀ c₀ hc₀ (ab ∘ congrArg _) (ac ∘ congrArg _) (bc ∘ congrArg _))
      (pow_ne_zero 2 hs)
  · intro a ha b hb c hc d hd ab ac ad bc bd cd
    obtain ⟨a₀,ha₀,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀,hb₀,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c₀,hc₀,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d₀,hd₀,rfl⟩ := Finset.mem_image.mp hd
    rw [circle]
    exact div_ne_zero (h.2 a₀ ha₀ b₀ hb₀ c₀ hc₀ d₀ hd₀ (ab ∘ congrArg _) (ac ∘ congrArg _) (ad ∘ congrArg _)
      (bc ∘ congrArg _) (bd ∘ congrArg _) (cd ∘ congrArg _)) (pow_ne_zero 4 hs)

def centres (σ τ : ℚ) (p : List Point) :=
  (GenericPlacement.place ∅ (σ*τ/32) p).map (rescale σ)

def reconstruct (σ : ℚ) (p : Point) : Point := (σ*p.1,σ*p.2)

private theorem remap_close {ps qs : List Point} {σ δ : ℚ} (hs : 0<σ)
    (h : List.Forall₂ (fun p q => InsertionBox.inside p q δ) ps qs) :
    List.Forall₂ (fun p y => InsertionBox.inside p (reconstruct σ y) δ) ps (qs.map (rescale σ)) := by
  have cancel (q : Point) : reconstruct σ (rescale σ q) = q := by
    apply Prod.ext <;> dsimp [reconstruct,rescale] <;> field_simp
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (by simpa only [cancel] using h) ih

theorem checked_centres (p : List Point) {σ τ : ℚ} (hs : 0<σ) (ht : 0<τ) :
    let y := centres σ τ p
    List.Forall₂ (fun a b => InsertionBox.inside a (reconstruct σ b) (σ*τ/32)) p y ∧
      y.Nodup ∧ general y.toFinset := by
  have close := GenericPlacement.perturb p (show 0<σ*τ/32 by positivity)
  dsimp only at close
  obtain ⟨near,distinct,generalPts,_⟩ := close
  refine ⟨remap_close hs near,distinct.map (injective hs.ne'),?_⟩
  let qs := GenericPlacement.place ∅ (σ*τ/32) p
  have eq : (qs.map (rescale σ)).toFinset = qs.toFinset.image (rescale σ) := by
    ext q
    simp
  change general (qs.map (rescale σ)).toFinset
  rw [eq]
  exact general_rescale _ generalPts hs.ne'

end MostLikelyDelaunay.GenericCentres

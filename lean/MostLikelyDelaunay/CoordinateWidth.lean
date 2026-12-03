-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.StabilityJitterBits
import MostLikelyDelaunay.StabilityScale
import MostLikelyDelaunay.SamplerLoop

namespace MostLikelyDelaunay.CoordinateWidth
open GridCurves RationalClearanceBits GenericPlacement

private theorem grid_size (n : ℕ) : n^3+2 ≤ 2^(3*Nat.clog 2 (n+1)+2) := by
  let h := Nat.clog 2 (n+1)
  have power : n ≤ 2^h := (Nat.le_succ n).trans (Nat.le_pow_clog (by decide) _)
  have cube := Nat.pow_le_pow_left power 3
  rw [←pow_mul,Nat.mul_comm h 3] at cube
  change _ ≤ 2^(3*h+2)
  rw [pow_add]
  have pos : 0 < (2:ℕ)^(3*h) := by positivity
  omega

private theorem selected_list (S : Finset Point) (ys : List Point) {δ : ℚ}
    {A D n K : ℕ} (hy : ∀ y∈ys,pointBound y A) (hd : bounded δ D)
    (size : S.card+ys.length≤n) (width : n^3+2≤2^K) :
    ∀ p∈place S δ ys,pointBound p (A+D+2*K+1) := by
  induction ys generalizing S with
  | nil => simp [place]
  | cons y ys ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | later
    · apply RationalClearanceGridBits.selected_bound S (hy y (by simp)) hd
      change S.card^3+2≤2^K
      have le : S.card≤n := by omega
      exact (Nat.add_le_add_right (Nat.pow_le_pow_left le 3) 2).trans width
    · have next := Finset.card_insert_le (select S y δ) S
      simp only [List.length_cons] at size
      exact ih (insert (select S y δ) S) (fun t ht=>hy t (List.mem_cons_of_mem _ ht))
        (by omega) p later

theorem centres {ys : List Point} {σ τ : ℚ} {A H T : ℕ}
    (hy : ∀ y∈ys,pointBound y A) (hs : bounded σ H) (ht : bounded τ T) :
    ∀ p∈GenericCentres.centres σ τ ys,
      pointBound p (A+2*H+T+6*Nat.clog 2 (ys.length+1)+10) := by
  let n:=ys.length
  have hd := divide (times_bound hs ht) (show bounded (32:ℚ) 5 by unfold bounded; decide +kernel)
  have all := selected_list (∅ : Finset Point) ys hy hd (by simp [n] : (∅ : Finset Point).card+ys.length≤n) (grid_size n)
  intro p hp
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  have hq' := all q hq
  exact ⟨CompletionBudget.bounded_mono (divide hq'.1 hs) (by dsimp only [n] at *;omega),
    CompletionBudget.bounded_mono (divide hq'.2 hs) (by dsimp only [n] at *;omega)⟩

theorem scale_width (B R T : ℕ) : bounded (StabilityPrecision.dyadic B R T)
    (StabilityPrecision.exponent B R T) := by
  have h:=PlacementCostExpr.nat_bounded (n:=2^StabilityPrecision.exponent B R T)
    (B:=StabilityPrecision.exponent B R T) le_rfl
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  simpa only [StabilityPrecision.dyadic,Nat.zero_add] using
    divide (show bounded (1:ℚ) 0 by unfold bounded; decide +kernel) h

end MostLikelyDelaunay.CoordinateWidth

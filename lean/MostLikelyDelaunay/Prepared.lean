-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.SiteMotion
import MostLikelyDelaunay.WorkingPrecision
import MostLikelyDelaunay.ProbabilityLocality

namespace MostLikelyDelaunay.Prepared
open GeometryLabels GeometryFields StabilityPrecision
open CandidateTemplate Enumerated WorkingPrecision Probability
open StabilityFaces IncirclePolynomial LocalCircumdisk

abbrev I (raw : List GridEdgeListProducer.Arc) (cap : ℕ) := Label (Enumerated.sites raw cap)
def sigma (raw : List GridEdgeListProducer.Arc) (cap s : ℕ) (τ : ℚ) :=
  dyadic (CompletionTheorem.bitTime (P raw cap) (S raw cap)) (s+2) (bits cap τ)
theorem positive (raw : List GridEdgeListProducer.Arc) (cap s : ℕ) (τ : ℚ) : 0<sigma raw cap s τ := by
  unfold sigma dyadic;positivity

variable {raw : List GridEdgeListProducer.Arc} (A : Template raw)
def off (cap : ℕ) : I raw cap→GridCurves.Point := globalOffset A.contacts t u field (label A)
def shifted (cap s : ℕ) (τ : ℚ) := SiteMotion.shifted (Enumerated.sites raw cap) (off A cap) (sigma raw cap s τ)
def cent (cap s : ℕ) (τ : ℚ) := SiteMotion.cent (Enumerated.sites raw cap) (off A cap) (sigma raw cap s τ) τ
def jit (cap s : ℕ) (τ : ℚ) := SiteMotion.jit (Enumerated.sites raw cap) (off A cap) (sigma raw cap s τ) τ

theorem offset_bound (cap : ℕ) (i : I raw cap) : IncircleStability.Box 1 (GridCurves.realPoint (off A cap i)) :=
  global_bound A.contacts t u field (label A) (distinct A cap) field_size i

theorem keep {cap s : ℕ} {τ : ℚ} (ht : 0<τ) (one : τ≤1) {L : Type*} (idx : L→I raw cap)
    (x : I raw cap→ℂ) (small : ∀ i,‖x (idx i)‖≤(2:ℝ)^s) :
    Preserves (fun i => GridCurves.realPoint ((Enumerated.sites raw cap).get (idx i)))
      (fun i => Mode.design (cent A cap s τ) (sigma raw cap s τ) x (idx i)) :=
  (SiteMotion.confined idx (off A cap) (offset_bound A cap) ht one (by positivity)
    (WorkingPrecision.radius s) (lower_tau cap ht) (lower_tau cap ht) x small).1

theorem metric {cap s : ℕ} {τ : ℚ} (ht : 0<τ) (one : τ≤1)
    (x : I raw cap→ℂ) (b : Block cap) (q : Cells A.D)
    (small : ∀ i,‖x ((chart A b q).vertex i)‖≤(2:ℝ)^s) :
    ∃ h : ℝ,h≤1/800 ∧ h≤((cell A b q).t:ℝ)/800 ∧
      ∀ i, LocalCircumdisk.radius (Mode.design (cent A cap s τ) (sigma raw cap s τ) x ((chart A b q).vertex i)-
        GridCurves.realPoint (site (cell A b q) i))≤h := by
  have h:= (SiteMotion.confined (chart A b q).vertex (off A cap) (offset_bound A cap) ht one (by positivity)
    (WorkingPrecision.radius s) (lower_tau cap ht) (min_param A b q τ) x small).2
  refine ⟨min (1/800) (((cell A b q).t:ℝ)/800),min_le_left ..,min_le_right ..,fun i=>?_⟩
  rw [←(chart A b q).reads i]
  exact le_min (h i).1 (h i).2

theorem tested {cap s : ℕ} {τ : ℚ} (ht : 0<τ) (one : τ≤1)
    (x : I raw cap→ℂ) (b : Block cap) (q : Cells A.D)
    (small : ∀ i,‖x ((chart A b q).vertex i)‖≤(2:ℝ)^s)
    (gap : (τ:ℝ) < |GeometryFieldSigns.score A.contacts t u field (label A) b x q|) :
    let P i:=Mode.design (cent A cap s τ) (sigma raw cap s τ) x ((chart A b q).vertex i)
    let Δ:=incircle (P 0) (P 1) (P 2) (P 3)
    Δ≠0 ∧ Mode.linear A.contacts t u (fun b=>(field b:ℝ)) (label A) b x q =
      decide (0< -GeometryArea.hand (cell A b q)*Δ) := by
  have bud := all_budgets (B:=CompletionTheorem.bitTime (P raw cap) (S raw cap))
    (by positivity : 0≤(2:ℝ)^s) (WorkingPrecision.radius s) (lower_tau cap ht) (min_param A b q τ)
  exact GeometryFieldSigns.tested A.contacts (Separate.radius (p raw cap) (c raw cap))
    t u field (Enumerated.sites raw cap) (label A) (distinct A cap) field_size b q (chart A b q)
    (global_reads A.D A.contacts t u (p raw cap) (c raw cap) (CandidateTemplate.base A) (ready A) (chart A) b q)
    (cent A cap s τ) (jit A cap s τ) bud.1 (by exact_mod_cast ht) (by exact_mod_cast one)
    (by linarith only [bud.2.2.2.1]) bud.2.1 (params b).1 (params b).2
    (SiteMotion.centers _ _ _ _) (SiteMotion.tiny _ _ (positive raw cap s τ) ht) x small gap

end MostLikelyDelaunay.Prepared

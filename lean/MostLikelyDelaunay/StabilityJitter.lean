-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GenericCentres
import MostLikelyDelaunay.DecisionPerturbation
import Mathlib.Data.List.Forall2

namespace MostLikelyDelaunay.StabilityJitter
open GridCurves GenericPlacement

private theorem place_length (ps : List Point) (S : Finset Point) (δ : ℚ) : (place S δ ps).length=ps.length := by
  induction ps generalizing S with
  | nil => rfl
  | cons p ps ih => simp only [place,List.length_cons,ih]

def adjust (y : Fin n→Point) (δ : ℚ) (i : Fin n) : Point :=
  (place ∅ δ (List.ofFn y)).get ⟨i.val,by rw [place_length,List.length_ofFn];exact i.isLt⟩

theorem adjust_spec (y : Fin n→Point) {δ : ℚ} (positive : 0<δ) :
    Function.Injective (adjust y δ) ∧ GenericPosition.general (Finset.univ.image (adjust y δ)) ∧
    ∀ i,InsertionBox.inside (y i) (adjust y δ i) δ := by
  let xs:=place ∅ δ (List.ofFn y)
  have len : xs.length=n := by rw [show xs=place ∅ δ (List.ofFn y) from rfl,place_length,List.length_ofFn]
  obtain ⟨close,distinct,generic,_⟩:=perturb (List.ofFn y) positive
  have list_eq : List.ofFn (adjust y δ)=xs := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using len.symm
    · intro j l r;rw [List.getElem_ofFn];rfl
  have range_eq : Finset.univ.image (adjust y δ)=xs.toFinset := by
    rw [←list_eq];ext z;simp
  refine ⟨List.nodup_ofFn.mp (list_eq ▸ distinct),range_eq ▸ generic,?_⟩
  intro i
  have h:=close.get (by simpa only [List.length_ofFn] using i.isLt : i.val<(List.ofFn y).length) (by simpa only [len] using i.isLt : i.val<xs.length)
  simpa only [adjust,List.get_eq_getElem,List.getElem_ofFn,Fin.eta] using h

theorem real_box {p y : Point} {δ : ℚ} (h : InsertionBox.inside p y δ) :
    IncircleStability.Box (δ:ℝ) (realPoint y-realPoint p) := by
  refine ⟨?_,?_⟩
  · change |(y.1:ℝ)-(p.1:ℝ)|≤(δ:ℝ);exact_mod_cast h.1.le
  · change |(y.2:ℝ)-(p.2:ℝ)|≤(δ:ℝ);exact_mod_cast h.2.le

def unitCenters (y : Fin n→Point) (σ τ : ℚ) (i : Fin n) : Point :=
  GenericCentres.rescale σ (adjust y (σ*τ/32) i)

theorem unit_spec (y : Fin n→Point) {σ τ : ℚ} (hs : 0<σ) (ht : 0<τ) :
    Function.Injective (unitCenters y σ τ) ∧ GenericPosition.general (Finset.univ.image (unitCenters y σ τ)) ∧
    ∀ i,InsertionBox.inside (y i) (GenericCentres.reconstruct σ (unitCenters y σ τ i)) (σ*τ/32) := by
  obtain ⟨inj,gen,near⟩:=adjust_spec y (show 0<σ*τ/32 by positivity)
  have images : Finset.univ.image (unitCenters y σ τ)=
      (Finset.univ.image (adjust y (σ*τ/32))).image (GenericCentres.rescale σ) := by
    rw [Finset.image_image];rfl
  refine ⟨(GenericCentres.injective hs.ne').comp inj,images ▸ GenericCentres.general_rescale _ gen hs.ne',?_⟩
  intro i
  rw [show GenericCentres.reconstruct σ (unitCenters y σ τ i)=adjust y (σ*τ/32) i by
    apply Prod.ext <;> dsimp [GenericCentres.reconstruct,GenericCentres.rescale,unitCenters] <;> field_simp]
  exact near i

end MostLikelyDelaunay.StabilityJitter

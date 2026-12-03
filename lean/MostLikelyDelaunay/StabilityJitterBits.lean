-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.StabilityJitter
import MostLikelyDelaunay.CompletionTheorem

namespace MostLikelyDelaunay.StabilityJitterBits
open GridCurves FaceCost FaceCost.Code FinishCost StabilityJitter

private theorem permWidth {xs ys : List Point} (h : xs.Perm ys) : width xs=width ys := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (fun v => width a+1+v) ih
  | swap a b xs => change width b+1+(width a+1+width xs)=width a+1+(width b+1+width xs);omega
  | trans h k ih ik => exact ih.trans ik

private def reverseC : Code (List Point) (List Point) where
  val := List.reverse
  cost x := 2*width x+1
  cap := .plus (.times (.k 3) .var) (.k 1)
  valid x := by rw [permWidth (List.reverse_perm x)];change _≤3*width x+1;omega

private theorem loopExact (acc ys : List Point) (δ : ℚ) :
    loop selectC acc (ys.map (fun y=>(y,δ)))=(GenericPlacement.place acc.toFinset δ ys).reverse++acc := by
  induction ys generalizing acc with
  | nil => simp [loop,GenericPlacement.place]
  | cons y ys ih =>
    rw [List.map_cons,loop,ih,List.toFinset_cons,selectC_val]
    simp [GenericPlacement.place,List.append_assoc]

def code : Code (List Point × ℚ × ℚ) (List Point) :=
  let tol : Code (List Point × ℚ × ℚ) ℚ := divQ (mul (left sndC) (right sndC)) (constC 32)
  let boxes := mapWith fstC (pair sndC (compose tol fstC))
  let ordered := compose reverseC (compose (runC selectC selectC_val) (pair (constC []) boxes))
  let σ : Code ((List Point × ℚ × ℚ) × Point) ℚ := left (right fstC)
  mapWith ordered (pair (divQ (left sndC) σ) (divQ (right sndC) σ))

theorem value (ys : List Point) (σ τ : ℚ) : code.val (ys,σ,τ)=GenericCentres.centres σ τ ys := by
  change (List.reverse (loop selectC [] (ys.map (fun p => (p,σ*τ/32))))).map _=_
  rw [loopExact,List.append_nil,List.reverse_reverse];rfl

theorem indexed (ys : Fin n→Point) (σ τ : ℚ) :
    code.val (List.ofFn ys,σ,τ)=List.ofFn (unitCenters ys σ τ) := by
  rw [value]
  unfold GenericCentres.centres
  apply List.ext_getElem
  · simp only [List.length_map,List.length_ofFn]
    have lp (l : List Point) (s : Finset Point) (δ : ℚ) : (GenericPlacement.place s δ l).length=l.length := by
      induction l generalizing s with
      | nil => rfl
      | cons y l ih => simp [GenericPlacement.place,ih]
    rw [lp,List.length_ofFn]
  · intro j old new
    simp only [List.getElem_map,List.getElem_ofFn,unitCenters,adjust,List.get_eq_getElem]

theorem polynomial_time : ∃ C k : ℕ,∀ ys : List Point,∀ σ τ : ℚ,
    width (code.val (ys,σ,τ))+code.cost (ys,σ,τ) ≤ C*(width (ys,σ,τ)+1)^k := by
  obtain ⟨C,k,p⟩:=code.cap.power
  exact ⟨C,k,fun y σ τ => (code.valid (y,σ,τ)).trans (p _)⟩

end MostLikelyDelaunay.StabilityJitterBits

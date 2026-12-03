-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.AffineInputs
import MostLikelyDelaunay.AffineSlice
import MostLikelyDelaunay.RationalOutput
import MostLikelyDelaunay.Fallback
import MostLikelyDelaunay.GaussianBins
import MostLikelyDelaunay.BudgetBounds

namespace MostLikelyDelaunay.Planar
open SampleSize EmpiricalSelection FairCoins Reduction
open IncirclePolynomial GridCurves

abbrev SeedDim (s : ℕ) := (2*s+1)+1
def coords (s : ℕ) : Fin (SeedDim s) ≃ Fin (s+1) × Fin 2 :=
  (finCongr (by unfold SeedDim;omega)).trans finProdFinEquiv.symm

abbrev Centres (s : ℕ) := Fin (s+1)→GridCurves.Point
abbrev Columns (s : ℕ) := Fin (s+1)→Fin 2→GridCurves.Point

def points {s : ℕ} (c : Centres s) (v : Columns s) (x : Fin (SeedDim s)→ℚ)
    (j : Fin (s+1)) : GridCurves.Point :=
  ((c j).1+x ((coords s).symm (j,0))*(v j 0).1+x ((coords s).symm (j,1))*(v j 1).1,
   (c j).2+x ((coords s).symm (j,0))*(v j 0).2+x ((coords s).symm (j,1))*(v j 1).2)

noncomputable def original {s : ℕ} (c : Centres s) (v : Columns s) (x : Fin (SeedDim s)→ℝ) :=
  TypeClassifier.classify (AffineInputs.locations (coords s) (fun i=>realPoint (c i))
    (fun i j=>realPoint (v i j)) x)

def rounded {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ)
    (w : Tape (SeedDim s*indexBits (s+1) ε)) :=
  RationalOutput.classify (points c v (fun i =>
    GaussianBins.rep (bins (s+1) ε) (QuantileBits.indices _ _ w i)))

def backup (s : ℕ) : Faces (s+1) :=
  (RationalOutput.classify (fun i : Fin (s+1)=>
    (((i.val:ℚ)+1),((i.val:ℚ)+1)^2))).getD ∅

theorem backup_eq (s : ℕ) : backup s=Fallback.faces (s+1) := by
  rw [backup,RationalOutput.correct]
  have points_eq : (fun i : Fin (s+1)=> realPoint (((i.val:ℚ)+1),((i.val:ℚ)+1)^2))=
      Fallback.sites (s+1) := by
    funext i; simp [realPoint,Fallback.sites,Fallback.curve,Fallback.x]
  rw [points_eq,TypeClassifier.geometric]
  simp [Fallback.generic,Fallback.faces]

def output {s : ℕ} (c : Centres s) (v : Columns s) (ε δ : ℚ)
    (w : Tape (draws ε δ*(SeedDim s*indexBits (s+1) ε))) :=
  validMode (CoinSampling.draws (draws ε δ) (rounded c v ε) w) (backup s)

private theorem agreement {s : ℕ} (c : Centres s) (v : Columns s) (ε : ℚ) :
    rounded c v ε=QuantileBits.classify (k:=indexBits (s+1) ε)
       (fun j=>(GaussianBins.rep (bins (s+1) ε) j:ℝ)) (original c v) := by
  funext w
  unfold rounded QuantileBits.classify original
  rw [RationalOutput.correct]
  congr 1;funext j
  simp [points,realPoint,AffineInputs.locations]

theorem valid {s : ℕ} (c : Centres s) (v : Columns s) (ε δ : ℚ) (w) :
    Fallback.Valid (output c v ε δ w) := by
  unfold output
  rw [backup_eq]
  apply Fallback.valid_selected
  intro t ht
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp ht
  change rounded c v ε _=some t at hi
  rw [rounded,RationalOutput.correct] at hi
  exact Fallback.valid_observed _ hi

theorem slices {s : ℕ} (c : Centres s) (v : Columns s) (i : Fin (SeedDim s)) (y : Fin (2*s+1)→ℝ) :
    ∃ f : QuantilePlane.Slice (s+1),QuantilePlane.Reads f
      (fun u=>original c v (QuantileProduct.insert i u y)) := by
  let C := fun i=>realPoint (c i)
  let V := fun i j=>realPoint (v i j)
  let p := AffineInputs.locations (coords s) C V (QuantileProduct.insert i 0 y)
  let t := ((coords s) i).1
  have eq : (fun u=>original c v (QuantileProduct.insert i u y)) =
      (fun u=>TypeClassifier.classify (Function.update p t
        (QuantilePredicates.moving (p t) (V t ((coords s) i).2) u))) :=
    funext (fun u=>congrArg TypeClassifier.classify (AffineInputs.line (coords s) C V i y u))
  rw [eq]
  apply AffineSlice.reads

theorem additive {s : ℕ} (c : Centres s) (v : Columns s)
    {ε δ : ℚ} (he : 0<ε) (hd : 0<δ) (small : δ<1) (target : Faces (s+1)) :
    let p:=GaussianBins.probability (original c v)
    let bits:=draws ε δ*(SeedDim s*indexBits (s+1) ε)
    1-(δ:ℝ)/2 ≤ (count (fun w : Tape bits => p target-(ε:ℝ)≤p (output c v ε δ w)):ℝ)/2^bits := by
  let : MeasurableSpace (Option (Faces (s+1))) := ⊤
  let : MeasurableSingletonClass (Option (Faces (s+1))) := ⟨fun _=>trivial⟩
  have meas : Measurable (original c v) := TypeClassifier.measurable.comp
    (AffineInputs.measurable (coords s) (fun i=>realPoint (c i)) (fun i j=>realPoint (v i j)))
  have h:= GaussianBins.guarantee (d:=2*s+1) (n:=s+1) (by omega) (original c v)
    meas (slices c v) he hd small (backup s) target
  unfold output
  rw [agreement]
  exact h

end MostLikelyDelaunay.Planar

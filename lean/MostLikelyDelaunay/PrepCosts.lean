-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.PrepRows
import MostLikelyDelaunay.MachineFront

namespace MostLikelyDelaunay.PrepCosts
open FaceCost BitArithmeticWords GraphShape PolynomialBounds PrepRows
open GridSparseLabelBits

structure Args where
  g : Graph
  m : ℕ
  b : ℕ
  r : ℕ

def size (x : Args) := bits x.g+x.m+x.b+x.r

theorem hBits : Bound size (fun x=>bits x.g) :=
  (input size).weaken (fun _=>by dsimp only [size];omega)
theorem hm : Bound size Args.m :=
  (input size).weaken (fun _=>by dsimp only [size];omega)
theorem hb : Bound size Args.b :=
  (input size).weaken (fun _=>by dsimp only [size];omega)
theorem hr : Bound size Args.r :=
  (input size).weaken (fun _=>by dsimp only [size];omega)

theorem repPoly {α X : Type} [Width α] {n : X→ℕ} (ls : X→List α) (r : X→ℕ)
    (a : Bound n (fun x=>width (ls x))) (b : Bound n r) :
    Bound n (fun x=>width (repeatRows (ls x) (r x)).val+(repeatRows (ls x) (r x)).cost) :=
  ((const n 2).add (((const n 4).mul b).mul (a.add (const n 1)))).weaken
    (fun x=>duplication (ls x) (r x))

theorem batch_poly :
    Bound size (fun x=>width (batch x.g.raw x.b x.r).val+(batch x.g.raw x.b x.r).cost) := by
  let v (x : Args):=base x.g.raw x.b
  let w (x : Args):=pairs.val (v x).val
  let zs (x : Args):=repeatRows (w x) x.r
  obtain ⟨P,bp⟩:=base_poly
  have bv : Bound size (fun x=>width (v x).val+(v x).cost) :=
    ((hBits.add hb).applyP P).weaken
      (fun x=>bp x.g.raw x.b x.g.degree x.g.simple x.g.planar)
  have bw : Bound size (fun x=>width (w x)+pairs.cost (v x).val) :=
    (((bv.weaken (g:=fun x=>width (v x).val) (fun _=>Nat.le_add_right ..))).applyP pairs.cap).weaken
      (fun x=>pairs.valid (v x).val)
  have bz : Bound size (fun x=>width (zs x).val+(zs x).cost) :=
    repPoly w Args.r (bw.weaken (fun _=>Nat.le_add_right ..)) hr
  have bt : Bound size (fun x=>width (tagRows.val (zs x).val)+tagRows.cost (zs x).val) :=
    ((bz.weaken (g:=fun x=>width (zs x).val) (fun _=>Nat.le_add_right ..)).applyP tagRows.cap).weaken
      (fun x=>tagRows.valid (zs x).val)
  apply (((bv.add bw).add bz).add bt).weaken
  intro x
  change width (tagRows.val (zs x).val)+((v x).cost+pairs.cost (v x).val+
    (zs x).cost+tagRows.cost (zs x).val)≤_
  omega

end MostLikelyDelaunay.PrepCosts

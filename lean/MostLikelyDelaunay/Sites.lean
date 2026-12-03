-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.SamplingBudget
import MostLikelyDelaunay.Planar
import MostLikelyDelaunay.LatticeNormalize

namespace MostLikelyDelaunay.Sites
open LayoutCode LayoutLists Planar
open RationalMachine (add mul)

abbrev Point := GridCurves.Point
abbrev Site := Point × Point × Point
abbrev Data := List Site × ℚ × ℚ

def sites {s : ℕ} (c : Centres s) (v : Columns s) : List Site :=
  List.ofFn (fun i=>(c i,v i 0,v i 1))

theorem map_range {α : Type} {n : ℕ} (f : ℕ→α) (g : Fin n→α) (h : ∀ i : Fin n,f i.val=g i) :
    (List.range n).map f=List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simpa only [List.getElem_map,List.getElem_range,List.getElem_ofFn] using h ⟨i,by simpa using hi⟩

theorem nth_val {α : Type} [Rep α] {n:ℕ} (f : Fin n→α) (i : Fin n) (d : α) :
    (nthD d).val (i.val,List.ofFn f)=f i := by
  change ((List.ofFn f).drop i.val).headD d=f i
  simp [List.headD_eq_head?_getD,List.head?_drop]

def affine : Op (Site × ℚ × ℚ) Point :=
  let coord (p : Op Point ℚ) := add (add (fst.L.comp p) (mul snd.L (fst.R.L.comp p))) (mul snd.R (fst.R.R.comp p))
  (coord fst).pair (coord snd)

abbrev E := List Site × List ℚ
def atSite : Op (E × ℕ) Point :=
  let site:=(snd.pair fst.L).comp (nthD (default : Site))
  let i:=snd.add snd
  let x:=(i.pair fst.R).comp (nthD 0)
  let y:=((i.add (konst 1)).pair fst.R).comp (nthD 0)
  (site.pair (x.pair y)).comp affine

def locations : Op E (List Point) :=
  (var.pair ((fst.comp length).comp LayoutFrameTools.range)).comp atSite.mapE

theorem locations_val {s : ℕ} (c : Centres s) (v : Columns s) (x : Fin (SeedDim s)→ℚ) :
    locations.val (sites c v,List.ofFn x)=List.ofFn (points c v x) := by
  change (List.range (List.ofFn _).length).map _=_
  rw [List.length_ofFn]
  apply map_range
  intro i
  let j:= (coords s).symm (i,0)
  let k:= (coords s).symm (i,1)
  have hj : i.val+i.val=j.val := by change _=0+2*i.val;omega
  have hk : i.val+i.val+1=k.val := by change _=1+2*i.val;omega
  change affine.val ((nthD (default : Site)).val (i.val,sites c v),
    (nthD (0:ℚ)).val (i.val+i.val,List.ofFn x),(nthD (0:ℚ)).val (i.val+i.val+1,List.ofFn x))=_
  rw [hk,hj,nth_val x j,nth_val x k]
  unfold sites
  rw [nth_val _ i]
  rfl

def parabolic : Op ℕ (List Point) :=
  let x:=add SamplingBudget.natRat (konst 1)
  LayoutFrameTools.range.comp (OpMap (x.pair (mul x x)))

theorem parabolic_val (n : ℕ) :
    parabolic.val n=List.ofFn (fun i : Fin n=>((i.val:ℚ)+1,((i.val:ℚ)+1)^2)) := by
  apply map_range
  intro i
  change (SamplingBudget.natRat.val i.val+1, (SamplingBudget.natRat.val i.val+1)*(SamplingBudget.natRat.val i.val+1))=_
  rw [SamplingBudget.natRat_val,pow_two]

end MostLikelyDelaunay.Sites

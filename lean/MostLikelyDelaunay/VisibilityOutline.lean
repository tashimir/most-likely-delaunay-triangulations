-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BarOutline
import MostLikelyDelaunay.OrthogonalChart
import Mathlib.Data.Fintype.Card

namespace MostLikelyDelaunay.VisibilityOutline

open OrthogonalVisibility

def ends {n m : ℕ} (endpoint : Fin m → Fin n) (v : Fin n) :=
  (List.finRange m).filter (fun e => decide (endpoint e=v))

def DegreeThree {n m : ℕ} (D : Bars n m) :=
  ∀ v, (ends D.high v).length + (ends D.low v).length = 3

def armOf {n m : ℕ} (D : Bars n m) (e : Fin m) : BarOutline.Arm :=
  ((column D e:ℤ),RouteGeometry.mid (corridor D e))

def outline {n m : ℕ} (D : Bars n m) (v : Fin n) : BarOutline.Bar :=
  ⟨left D v,right D v,level D v,
    ((ends D.high v).map (armOf D)).mergeSort (fun a b => decide (a.1 ≤ b.1)),
    ((ends D.low v).map (armOf D)).mergeSort (fun a b => decide (b.1 ≤ a.1))⟩

def centres {n m : ℕ} (D : Bars n m) :=
  BarOutline.allCentres (List.ofFn (outline D)) (List.ofFn fun e => RouteGeometry.bridge (corridor D e))

theorem degree {n m : ℕ} (D : Bars n m) (cubic : DegreeThree D) (v : Fin n) :
    (outline D v).down.length + (outline D v).up.length = 3 := by
  simpa only [outline,List.length_mergeSort,List.length_map] using cubic v

private theorem flat_length {α β : Type} (f : α → List β) (vs : List α)
    (bound : ∀ v∈vs,(f v).length≤3) : (vs.flatMap f).length≤3*vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have h := bound v (by simp)
    have tail := ih (fun x hx => bound x (.tail _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem edge_count {n m : ℕ} (D : Bars n m) (cubic : DegreeThree D) : m≤3*n := by
  let all := (List.finRange n).flatMap (ends D.low)
  have covers : (Finset.univ : Finset (Fin m)) ⊆ all.toFinset := by
    intro e _
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    exact ⟨D.low e,List.mem_finRange _,by simp [ends,List.mem_finRange]⟩
  have hcard := Finset.card_le_card covers
  have bound := flat_length (ends D.low) (List.finRange n) (by
    intro v _; have := cubic v; omega)
  simpa [all] using (hcard.trans (List.toFinset_card_le all)).trans bound

theorem arm_bounded {n m : ℕ} (D : Bars n m) (e : Fin m) :
    BarOutline.InBox (bound n m) (armOf D e) := by
  obtain ⟨vtx,ed⟩ := coordinate_bound D
  have hx := ed e
  have lo := (vtx (D.low e)).2.2
  have hi := (vtx (D.high e)).2.2
  unfold BarOutline.InBox armOf RouteGeometry.mid corridor
  dsimp; omega

theorem outline_bounded {n m : ℕ} (D : Bars n m) (v : Fin n) :
    BarOutline.Bounded (bound n m) (outline D v) := by
  obtain ⟨a,b,c⟩ := (coordinate_bound D).1 v
  refine ⟨⟨by simp [outline],by dsimp only [outline]; exact_mod_cast a⟩,⟨by simp [outline],by dsimp only [outline]; exact_mod_cast b⟩,
    ⟨by simp [outline],by dsimp only [outline]; exact_mod_cast c⟩,?_,?_⟩
  all_goals intro p hp; obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hp)
            exact arm_bounded D e

theorem quadratic_grid {n m : ℕ} (hm : m≤3*n) : bound n m ≤ 3000*(n+1)^2 := by
  have a : n+m+2 ≤ 5*(n+1) := by omega
  have b : 2*n+m+1 ≤ 5*(n+1) := by omega
  have h := Nat.mul_le_mul a b
  unfold bound; nlinarith only [h,a,Nat.zero_le n,Nat.zero_le (n*n)]

theorem cubic_output {n m : ℕ} (D : Bars n m) (cubic : DegreeThree D) :
    (centres D).length ≤ 96643*(n+1)^3 := by
  have hm := edge_count D cubic
  have box := quadratic_grid hm
  have size (v : Fin n) : BarOutline.Bounded (3000*(n+1)^2) (outline D v) := by
    obtain ⟨hl,hr,hy,hd,hu⟩ := outline_bounded D v
    have inc {a : ℤ} (h : BarOutline.InRange (bound n m) a) :
        BarOutline.InRange (3000*(n+1)^2) a := by unfold BarOutline.InRange at *; omega
    have enlarge {p : BarOutline.Grid} (h : BarOutline.InBox (bound n m) p) :
        BarOutline.InBox (3000*(n+1)^2) p := by unfold BarOutline.InBox at *; omega
    exact ⟨inc hl,inc hr,inc hy,fun z hz => enlarge (hd z hz),fun z hz => enlarge (hu z hz)⟩
  apply (BarOutline.cubic_count (List.ofFn (outline D)) _ (c:=3000) ?_ ?_).trans_eq
  · simp
  · intro b hb; obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hb
    simpa only [List.length_ofFn] using And.intro (size v) (degree D cubic v).le
  · simpa only [List.length_ofFn] using hm

end MostLikelyDelaunay.VisibilityOutline

-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.CountingGrid
import MostLikelyDelaunay.CountingLists
import MostLikelyDelaunay.RankFaceCount

namespace MostLikelyDelaunay.CountingCandidates
open CountingLocal CountingGrid CountingLists
open TypeClassifier Reduction LocalFaces IncirclePolynomial

def internal (n : ℕ) := pool (near n) ∅
def triples (n : ℕ) := (boundary n).powersetCard 3
def candidates (n : ℕ) := ((internal n).powerset ×ˢ
  limited (triples n) (2*(boundary n).card)).image fun p=>p.1∪p.2

theorem membership {n} {p : Fin n→Point} {F : Faces n} (h : boxes p)
    (generic : classify p=some F) (hx : Function.Injective (fun i => (p i).1)) :
    F∈candidates n := by
  classical
  let L := internal n
  let A := F.filter (· ⊆ boundary n)
  have ea := (RankIncidence.sites_of_face generic).2
  have loc := supported p (boundary n) (near n) (fun _ hi=>cover h hi) (nearby h)
  have coverF : F⊆L∪A := by
    intro t ht
    have pick := loc (ea ▸ ht)
    rcases Finset.mem_union.mp pick with yes|border
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ yes)
    · have sub : t⊆boundary n := Finset.mem_powerset.mp (Finset.mem_filter.mp border).1
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,sub⟩)
  have memberA : A∈limited (triples n) (2*(boundary n).card) := by
    apply mem_limited.mpr
    refine ⟨?_,RankFaceCount.bound_on_labels generic hx _⟩
    intro t ht
    obtain ⟨tF,tB⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_powersetCard.mpr ⟨tB,(Finset.mem_filter.mp (ea ▸ tF)).2.1⟩
  refine Finset.mem_image.mpr ⟨(F∩L,A),Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,memberA⟩,?_⟩
  ext t
  change t∈(F∩L)∪A ↔ _
  constructor
  · intro ht
    rcases Finset.mem_union.mp ht with l|r
    · exact (Finset.mem_inter.mp l).1
    · exact (Finset.mem_filter.mp r).1
  · intro ht
    exact (Finset.mem_union.mp (coverF ht)).elim
      (fun v=>Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht,v⟩)) (Finset.mem_union_right _)

theorem card_bound {n : ℕ} (hn : 1≤n) :
    (candidates n).card ≤ (2^(121^2+3456))^n := by
  let b := (boundary n).card
  have l : (internal n).card≤n*121^2 := by simpa [internal] using pool_size (near n) near_size ∅
  have t : (triples n).card≤b^3 := by simpa [triples,Finset.card_powersetCard,b] using Nat.choose_le_pow b 3
  have small : (limited (triples n) (2*b)).card≤2^(3456*n) :=
    (card_limited _ _).trans ((Nat.pow_le_pow_left (Nat.succ_le_succ t) _).trans
      (boundary_budget (k:=side n) (Nat.succ_pos _) (side_sq hn) (boundary_size n)))
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_powerset]
  calc _ ≤ 2^(n*121^2)*2^(3456*n) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) small
       _ = _ := by rw [←pow_add,←pow_mul];congr 1;ring

end MostLikelyDelaunay.CountingCandidates

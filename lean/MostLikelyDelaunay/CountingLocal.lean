-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.CountingFaces
import MostLikelyDelaunay.GaussianFourCoordinates

namespace MostLikelyDelaunay.CountingLocal
open LocalFaces LocalCircumdisk IncirclePolynomial

noncomputable section
def zpoint (p : Point) : ℂ := ⟨p.1,p.2⟩

private theorem distance (p q : Point) : ‖zpoint p-zpoint q‖^2=sqdist p q := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  change (p.1-q.1)*(p.1-q.1)+(p.2-q.2)*(p.2-q.2)=(p.1-q.1)^2+(p.2-q.2)^2
  ring

theorem voronoi {n} (p : Fin n→Point) (i : Fin n) (z : Point)
    (cover : ∀ y : ℂ,‖y-zpoint (p i)‖≤2 → ∃ j,‖zpoint (p j)-y‖≤1)
    (empty : ∀ j,sqdist (p i) z ≤ sqdist (p j) z) :
    ‖zpoint z-zpoint (p i)‖<2 := by
  let a := zpoint (p i)
  let v := zpoint z-a
  let r := ‖v‖
  change r<2
  by_contra! far
  have pos : 0<r := by linarith
  let t := 2/r
  have ht1 : t≤1 := (div_le_one pos).mpr far
  let y := a + t • v
  have along : ‖y-a‖=2 := by simp [y,t,r,pos.ne']
  obtain ⟨j,jy⟩ := cover y along.le
  have rem : ‖zpoint z-y‖=r-2 := by
    have sub : zpoint z-y = (1-t) • v := by rw [sub_smul,one_smul];dsimp [v,y];abel
    rw [sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht1)]
    change (1-2/r)*r=r-2
    field_simp
  have low : r ≤ ‖zpoint (p j)-zpoint z‖ := by
    change ‖zpoint z-zpoint (p i)‖ ≤ _
    rw [norm_sub_rev]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa only [distance] using empty j
  have tri : ‖zpoint (p j)-zpoint z‖≤‖zpoint (p j)-y‖+‖zpoint z-y‖ := by
    simpa only [dist_eq_norm,norm_sub_rev y (zpoint z)] using dist_triangle (zpoint (p j)) y (zpoint z)
  linarith

theorem neighbours {n} (p : Fin n→Point) (F : Finset (Fin n)) (i j : Fin n)
    (cover : ∀ y : ℂ,‖y-zpoint (p i)‖≤2 → ∃ s,‖zpoint (p s)-y‖≤1)
    (member : F∈labelledTriangles p Finset.univ) (hi : i∈F) (hj : j∈F) :
    ‖zpoint (p j)-zpoint (p i)‖<4 := by
  classical
  obtain ⟨_,_,z,r,eqn,empty⟩ := Finset.mem_filter.mp member
  have rad := voronoi p i z cover (fun k=> (eqn _ hi).le.trans (empty k (Finset.mem_univ _)))
  have same : ‖zpoint (p j)-zpoint z‖=‖zpoint z-zpoint (p i)‖ := by
    rw [norm_sub_rev (zpoint z) (zpoint (p i))]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [distance,distance,eqn _ hj,eqn _ hi]
  have tri := dist_triangle (zpoint (p j)) (zpoint z) (zpoint (p i))
  simp only [dist_eq_norm] at tri
  linarith

def localFaces {n} (near : Fin n → Finset (Fin n)) (i : Fin n) :=
  ((near i) ×ˢ (near i)).image fun p => ({i,p.1,p.2}:Finset (Fin n))

def pool {n} (near : Fin n→Finset (Fin n)) (U : Finset (Finset (Fin n))) :=
  Finset.univ.biUnion (localFaces near) ∪ U

theorem pool_size {n d} (near : Fin n→Finset (Fin n))
    (lim : ∀ i,(near i).card≤d) (U : Finset (Finset (Fin n))) :
    (pool near U).card ≤ n*d^2+U.card := by
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_right
  apply le_trans Finset.card_biUnion_le
  calc (∑ i, (localFaces near i).card) ≤ ∑ _ : Fin n,d^2 := Finset.sum_le_sum fun i _ => by
         apply Finset.card_image_le.trans
         rw [Finset.card_product,pow_two]
         exact Nat.mul_le_mul (lim i) (lim i)
       _ = _ := by simp

theorem supported {n} (p : Fin n→Point) (B : Finset (Fin n)) (near : Fin n→Finset (Fin n))
    (cover : ∀ i∉B,∀ y : ℂ,‖y-zpoint (p i)‖≤2 → ∃ j,‖zpoint (p j)-y‖≤1)
    (nearby : ∀ i j, ‖zpoint (p j)-zpoint (p i)‖<4 → j∈near i) :
    labelledTriangles p Finset.univ ⊆ pool near (labelledTriangles p B) := by
  classical
  intro F hF
  by_cases edge : F⊆B
  · exact Finset.mem_union.mpr (.inr (CountingFaces.restrict p edge (Finset.subset_univ _) hF))
  · obtain ⟨i,hi,good⟩ := Finset.not_subset.mp edge
    have size : F.card=3 := (Finset.mem_filter.mp hF).2.1
    obtain ⟨b,c,bc,rest⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hi,size]: (F.erase i).card=2)
    have E : F={i,b,c} := by rw [←Finset.insert_erase hi,rest]
    have nb (j) (hj:j∈F) := nearby i j (neighbours p F i j (cover i good) hF hi hj)
    have pair : (b,c)∈(near i) ×ˢ (near i) := Finset.mem_product.mpr
      ⟨nb b (by simp [E]),nb c (by simp [E])⟩
    exact Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨(b,c),pair,E.symm⟩⟩))

end
end MostLikelyDelaunay.CountingLocal

-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.GeometryRead
import MostLikelyDelaunay.StabilityFaces

namespace MostLikelyDelaunay.GeometryObservation

open IncirclePolynomial LocalCircumdisk LocalFaces ReadDecoder CellRealization GeometryLabels GeometryArea
open StabilityBounds

private theorem inc_sub (a b c d o : Point) : incircle (a-o) (b-o) (c-o) (d-o)=incircle a b c d := by
  simpa only [sub_eq_add_neg] using DecisionPerturbation.translated a b c d (-o)

theorem observe {xs : List GridCurves.Point} {c : Cell} (chart : Chart xs c)
    (par : 0<c.t ∧ c.t<1/4) (world : Label xs → Point) (S : Finset (Label xs))
    (mem : ∀ i,chart.vertex i∈S)
    (keep : StabilityFaces.Preserves (fun i : S => GridCurves.realPoint (xs.get i.val))
      (fun i : S => world i.val))
    {h : ℝ} (bound : h≤1/800) (fine : h≤(c.t:ℝ)/800)
    (small : ∀ i,radius (world (chart.vertex i)-GridCurves.realPoint (site c i))≤h)
    (hn : incircle (world (chart.vertex 0)) (world (chart.vertex 1))
      (world (chart.vertex 2)) (world (chart.vertex 3)) ≠ 0) :
    let v := chart.vertex
    let read := cellSign (fun s side => decide (labelledFace v (s == false) side ∈ labelledTriangles world Finset.univ))
    let test := (-hand c)*incircle (world (v 0)) (world (v 1)) (world (v 2)) (world (v 3))
    (∀ z,read=some z → z=decide (0<test)) ∧ (read=none → ∃ i∉S,LatticePacking.reaches (world i) c.pos) := by
  classical
  intro v read test
  let o := LatticePacking.centre c.pos
  let base (i : Label xs) := GridCurves.realPoint (xs.get i)
  let P (i : Label xs) := world i-o
  let quartet (i) := P (v i)
  have reads (i) : base (v i)-o=centered c i := by
    change GridCurves.realPoint (xs.get (chart.vertex i))-_=_; rw [chart.reads]; rfl
  have near (i) : radius (quartet i - centered c i)≤h := by
    change radius ((world (v i)-o)-(GridCurves.realPoint (site c i)-o))≤h
    simpa only [show (world (v i)-o)-(GridCurves.realPoint (site c i)-o)=world (v i)-GridCurves.realPoint (site c i) by abel] using small i
  have geom := GeometryRead.triple par quartet bound fine near
  have ht : 0<(c.t:ℝ) := by exact_mod_cast par.1
  have exterior (i) (j : Label xs) (hj : j∈S) (away : ∀ l,v l≠j) :
      Outside (quartet (tri i).1) (quartet (tri i).2.1) (quartet (tri i).2.2) (P j) := by
    let a := (tri i).1; let b := (tri i).2.1; let k := (tri i).2.2
    have rad (l : Fin 4) : sqdist (centered c l) 0=1 := by rw [sqdist,sub_zero,←sq_radius,local_unit]; norm_num
    have xrad : 1<sqdist (base j-o) 0 := by
      have hq:=chart.exterior j away
      change 1<normSq ((GridCurves.realPoint _-LatticePacking.centre c.pos)-0)
      rw [sub_zero]
      dsimp [normSq,GridCurves.realPoint,LatticePacking.centre,VoronoiSegment.sq,centre] at *
      exact_mod_cast hq
    have bg := circle_power _ _ _ (base j-o) _ (rad a) (rad b) (rad k)
    let I := incircle (base (v a)) (base (v b)) (base (v k)) (base j)
    let J := incircle (world (v a)) (world (v b)) (world (v k)) (world j)
    have main : (-hand c)*I<0 := by
      change (-hand c)*incircle _ _ _ _<0
      rw [←inc_sub _ _ _ _ o,reads a,reads b,reads k,bg,←mul_assoc]
      exact mul_neg_of_pos_of_neg (ht.trans_le (base_area c par i)) (sub_neg.mpr xrad)
    have nI : I≠0 := by rintro e; rw [e,mul_zero] at main; exact lt_irrefl _ main
    have same : sameSign I J := keep.incircle ⟨v a,mem a⟩ ⟨v b,mem b⟩ ⟨v k,mem k⟩ ⟨j,hj⟩ nI
    apply (outside_iff _ _ _ _ (geom i).1).mpr
    change (-hand c)*incircle (_-o) (_-o) (_-o) (_-o)≤0
    rw [inc_sub]
    change (-hand c)*J≤0
    rcases hand_cases c with e|e
    · rw [e,neg_one_mul] at main ⊢; exact neg_nonpos.mpr ((same.1.mp (neg_neg_iff_pos.mp main)).le)
    · rw [e,neg_neg,one_mul] at main ⊢; exact (same.2.mp main).le
  have ext : ∀ x∈P '' (S : Set (Label xs)),x≠quartet 0 → x≠quartet 1 → x≠quartet 2 → x≠quartet 3 →
      Outside (quartet 0) (quartet 1) (quartet 2) x ∧ Outside (quartet 0) (quartet 2) (quartet 3) x ∧
      Outside (quartet 0) (quartet 1) (quartet 3) x ∧ Outside (quartet 1) (quartet 2) (quartet 3) x := by
    rintro _ ⟨j,hj,rfl⟩ h0 h1 h2 h3
    have away (l : Fin 4) : v l≠j := by
      intro eq; have e := congrArg P eq.symm
      fin_cases l <;> first | exact h0 e | exact h1 e | exact h2 e | exact h3 e
    exact ⟨exterior 0 j hj away,exterior 1 j hj away,exterior 2 j hj away,exterior 3 j hj away⟩
  have nzero : test≠0 := by
    apply mul_ne_zero _ hn
    rcases hand_cases c with e|e <;> rw [e] <;> norm_num
  have det : (-hand c)*incircle (quartet 0) (quartet 1) (quartet 2) (quartet 3) = test := by
    dsimp only [quartet,P,test]; rw [inc_sub]
  have lem := CellObservation.labelled_sign P (T:=Finset.univ) (Finset.subset_univ S) v mem false
    (geom 0).1 (geom 1).1 (geom 2).1 (geom 3).1 ext (fun ex => nzero (det.symm.trans ex)) (geom 0).2 (geom 2).2
  have sameout : labelledTriangles P Finset.univ =labelledTriangles world Finset.univ := GeometryRead.shift ..
  rw [sameout] at lem
  refine ⟨?_,?_⟩
  · intro z hz
    have zbit := lem.1 z hz
    change z = (decide ((-hand c)*incircle (quartet 0) (quartet 1) (quartet 2) (quartet 3)<0) == false) at zbit
    rw [det] at zbit
    rcases lt_or_gt_of_ne nzero with neg|pos
    · simpa [neg,neg.not_gt] using zbit
    · simpa [pos,pos.not_gt] using zbit
  · intro missing
    obtain ⟨j,_,out,close⟩:=lem.2 missing
    exact ⟨j,out,close.le⟩

end MostLikelyDelaunay.GeometryObservation

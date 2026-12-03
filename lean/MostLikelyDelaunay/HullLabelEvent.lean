-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullFixedLabels
import MostLikelyDelaunay.HullProbeLabels
import MostLikelyDelaunay.HullGaussianRegion
import MostLikelyDelaunay.HullUnionMass
import MostLikelyDelaunay.HullJitterTail

namespace MostLikelyDelaunay.HullLabelEvent
open Set IncirclePolynomial HullFixedLabels HullGeometry HullSupport
open HullGaussianRegion

private abbrev Old (m : ℕ) := Anchor m ⊕ Fin m
private abbrev Full (m : ℕ) := Label (Anchor m) (Fin m)

private def emb {m : ℕ} : Old m → Full m
  | .inl a => .inl a
  | .inr i => .inr (.inl i)

private def probe {m : ℕ} : Full m := .inr (.inr ())

private theorem emb_inj {m : ℕ} : Function.Injective (emb (m:=m)) := by
  rintro (a|i) (b|j) h <;> simp_all [emb]

private theorem exclude_probe {m : ℕ} (F : Full m → Point) :
    range (fun k : {k : Full m // k≠probe} => F k) = range (fun k : Old m => F (emb k)) := by
  ext x
  constructor
  · rintro ⟨⟨a|i|u,h⟩,rfl⟩
    · exact ⟨.inl a,rfl⟩
    · exact ⟨.inr i,rfl⟩
    · exact (h (by cases u; rfl)).elim
  · rintro ⟨a|i,rfl⟩
    exacts [⟨⟨.inl a,by simp [probe]⟩,rfl⟩,⟨⟨.inr (.inl i),by simp [probe]⟩,rfl⟩]

private theorem exclude_old {m : ℕ} (F : Full m → Point) (k : Old m) :
    range (fun j : {j : Full m // j≠emb k}=> F j) =
      insert (F probe) (range fun j : {j : Old m // j≠k}=> F (emb j)) := by
  ext x
  constructor
  · rintro ⟨⟨a|i|u,h⟩,rfl⟩
    · exact Or.inr ⟨⟨.inl a,fun e=>h (congrArg emb e)⟩,rfl⟩
    · exact Or.inr ⟨⟨.inr i,fun e=>h (congrArg emb e)⟩,rfl⟩
    · cases u; exact Or.inl rfl
  · rintro (rfl|⟨⟨j,ne⟩,rfl⟩)
    · exact ⟨⟨probe,by cases k <;> simp [probe,emb]⟩,rfl⟩
    · exact ⟨⟨emb j,fun e=>ne (emb_inj e)⟩,rfl⟩

private theorem inserted {m : ℕ} (X : Fin m → Point) (k : Old m) :
    insert (old X k) (others X k) = range (old X) := by
  ext x
  constructor
  · rintro (rfl|⟨⟨j,_⟩,rfl⟩)
    exacts [⟨k,rfl⟩,⟨j,rfl⟩]
  · rintro ⟨j,rfl⟩
    by_cases e:j=k
    · exact Or.inl (congrArg (old X) e)
    · exact Or.inr ⟨⟨j,e⟩,rfl⟩

private theorem others_inh {m : ℕ} (X : Fin m → Point) (k : Old m) :
    (others X k).Nonempty := by
  let a : Old m := .inl (.inr false)
  let b : Old m := .inl (.inr true)
  by_cases e : a=k
  · exact ⟨_,⟨⟨b,by rw [←e];simp [a,b]⟩,rfl⟩⟩
  · exact ⟨_,⟨⟨a,e⟩,rfl⟩⟩

theorem labels_iff {m : ℕ} (hm : 0<m) (cen : Fin m→Point) (s : Fin m→ℝ)
    (o : Point) (S : Finset (Fin m)) (z : Fin m→Point) (y : Point)
    (hx:∀i,|(cen i+s i • z i).1-(middle m i).1|≤1/(m+1:ℝ))
    (hy:∀i,|(cen i+s i • z i).2-(middle m i).2|≤1)
    (sep:∀k,o+y≠old (fun i => cen i + s i • z i) k) :
    (z,y)∈labelEvent (pos m) cen s o S ↔
      (∀ i : Fin m, i∈S ↔ height m i (cen i + s i • z i)<0) ∧
      o+y∈convexHull ℝ (range (old (fun i => cen i + s i • z i))) := by
  classical
  let X := fun i => cen i + s i • z i
  let F := location (pos m) cen s o (z,y)
  have loc (k:Old m) : F (emb k)=old X k := by cases k <;> rfl
  have excProbe : range (fun j : {j : Full m // j≠probe} => F j)=range (old X) := by
    rw [exclude_probe];simp_rw [loc]
  have excOld (k:Old m) : range (fun j : {j : Full m // j≠emb k}=>F j)=
      insert (o+y) (others X k) := by
    rw [exclude_old];simp_rw [loc];rfl
  have stable (p:o+y∈convexHull ℝ (range (old X))) (k:Old m) :
      F (emb k)∉convexHull ℝ (range (fun j : {j : Full m // j≠emb k}=>F j)) ↔
      old X k∉convexHull ℝ (others X k) := by
    rw [loc,excOld]
    exact HullProbeLabels.unchanged (others_inh X k) (sep k) (inserted X k ▸ p)
  change (∀ j : Full m, j∈target S ↔ F j∉convexHull ℝ (range (fun k : {k : Full m // k≠j}=>F k))) ↔ _
  constructor
  · intro all
    have p:o+y∈convexHull ℝ (range (old X)) := by
      have h:=all probe
      rw [excProbe] at h
      simpa [probe,target,F,location] using h
    refine ⟨fun i=>?_,p⟩
    have e:=(all (emb (.inr i))).trans (stable p (.inr i))
    simpa [emb,target] using (e.trans (candidate X hx hy i))
  · rintro ⟨mask,p⟩ j
    rcases j with a|i|u
    · have active : old X (.inl a)∉convexHull ℝ (others X (.inl a)) := by
        rcases a with k|b
        exacts [lower_anchor hm X hx hy k,top_anchor hm X hx hy b]
      have h := (stable p (.inl a)).mpr active
      simpa [emb,target] using h
    · have h := (mask i).trans ((candidate X hx hy i).symm.trans (stable p (.inr i)).symm)
      simpa [emb,target] using h
    · cases u
      change probe∈target S ↔ F probe∉convexHull ℝ (range (fun j : {j : Full m // j≠probe}=>F j))
      rw [excProbe]
      simpa [probe,target,F,location] using p

open MeasureTheory ProbabilityTheory HullAntiConcentration HullInside
open HullBands HullPolygon HullProductRegion

private theorem probe_distinct_ae {m : ℕ} (o : Point) (X : Fin m→Point) :
    ∀ᵐ y ∂standardPair, ∀ k, o+y≠old X k := by
  rw [ae_all_iff]
  intro k
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have null : standardPair (({(old X k).1-o.1}:Set ℝ) ×ˢ (univ:Set ℝ))=0 := by
    simp [standardPair]
  rw [ae_iff]
  apply measure_mono_null _ null
  intro y h
  have h' : o+y=old X k := by simpa using h
  exact ⟨show y.1=(old X k).1-o.1 by
    have v:=congrArg Prod.fst h'; change o.1+y.1=_ at v; linarith, trivial⟩

open scoped Classical in
private theorem mask_indicator {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (E : I→Set Point) (z : I→Point) :
    mask S E z = if (∀ i, i∈S ↔ z i∈E i) then 1 else 0 := by
  classical
  change (∏ i, (if i∈S then E i else (E i)ᶜ).indicator (1 : Point→ℝ) (z i))=_
  split_ifs with h
  · apply Finset.prod_eq_one
    intro i _
    by_cases e : i∈S
    · simp [e,(h i).mp e]
    · simp [e,mt (h i).mpr e]
  · obtain ⟨i,hi⟩:=not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases e : i∈S
    · have f:z i∉E i := by intro hy; exact hi ⟨fun _=>hy,fun _=>e⟩
      simp [e,f]
    · have f:z i∈E i := by by_contra hn; exact hi ⟨fun w=>(e w).elim,fun w=>(hn w).elim⟩
      simp [e,f]

theorem section_probability {m : ℕ} (hm : 0<m) (cen : Fin m→Point) (s : Fin m→ℝ)
    (o : Point) (S : Finset (Fin m)) (z : Fin m→Point)
    (hx:∀i,|(cen i+s i • z i).1-(middle m i).1|≤1/(m+1:ℝ))
    (hy:∀i,|(cen i+s i • z i).2-(middle m i).2|≤1) :
    standardPair.real (Prod.mk z ⁻¹' labelEvent (pos m) cen s o S) =
      mask S (fun i=>crosses (lower m i) (lower m (i.val+1)) (cen i) (s i)) z *
        (standardPair.real {y:Point | o+y∈convexHull ℝ (range (pos m))} +
         ∑ i∈S,standardPair.real (Prod.mk (z i) ⁻¹'
           randomCap (lower m i) (lower m (i.val+1)) (cen i) o (s i))) := by
  classical
  let X := fun i => cen i + s i • z i
  let Y := fun i:ℕ => if h:i<m then X ⟨i,h⟩ else 0
  have YX (i:Fin m) : Y i=X i := by simp [Y]
  have hY : (fun i:Fin m=>Y i)=X := funext YX
  have hu := HullUnionMass.probe hm o Y
    (fun i h=>by simpa [Y,h,X] using hx ⟨i,h⟩)
    (fun i h=>by simpa [Y,h,X] using hy ⟨i,h⟩)
  dsimp only at hu
  have cross (i:Fin m) : z i∈crosses (lower m i) (lower m (i.val+1)) (cen i) (s i) ↔
      height m i (X i)<0 := by
    change orient _ _ (X i)<0 ↔ _
    rw [oriented];constructor <;> intro h <;> linarith
  let H := convexHull ℝ (range (old X))
  have hHull : H=allSites m Y := by
    change convexHull ℝ (range (old X))=_
    rw [←range_old Y,hY]
  rw [mask_indicator]
  by_cases h : ∀i:Fin m,i∈S ↔ height m i (X i)<0
  · have hc := fun i=>(h i).trans (cross i).symm
    simp [hc]
    have ae : Prod.mk z ⁻¹' labelEvent (pos m) cen s o S =ᵐ[standardPair] {y:Point | o+y∈H} := by
      filter_upwards [probe_distinct_ae o X] with y hy'
      exact propext ((labels_iff hm cen s o S z y hx hy hy').trans (and_iff_right h))
    have same : (Finset.univ.filter fun i:Fin m=>height m i (Y i)<0)=S := by
      ext i;simp [YX,(h i).symm]
    rw [measureReal_congr ae,hHull,hu,same,core_range]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [YX];rfl
  · have hc : ¬∀i:Fin m,i∈S ↔ z i ∈ crosses (lower m i) (lower m (i.val+1)) (cen i) (s i) :=
      fun e=> h (fun i=>(e i).trans (cross i))
    simp only [hc, ↓reduceIte, zero_mul]
    have ae : Prod.mk z ⁻¹' labelEvent (pos m) cen s o S =ᵐ[standardPair] (∅:Set Point) := by
      filter_upwards [probe_distinct_ae o X] with y hy'
      apply propext
      exact ⟨fun he=>(h ((labels_iff hm cen s o S z y hx hy hy').mp he).1).elim,False.elim⟩
    rw [measureReal_congr ae,measureReal_empty]

def outside {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) : Set (Fin m→Point) :=
  (⋂ i : Fin m, {z | |(cen i+s i • z i).1-(middle m i).1|≤1/(m+1:ℝ)} ∩
                  {z | |(cen i+s i • z i).2-(middle m i).2|≤1})ᶜ

private theorem outside_meas {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ) :
    MeasurableSet (outside cen s) := by
  apply MeasurableSet.compl
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.inter <;> apply measurableSet_le _ measurable_const <;> fun_prop

theorem physical_probability {m : ℕ} (hm : 0<m) (cen : Fin m→Point) (s : Fin m→ℝ)
    (positive : ∀i,0<s i) (o : Point) (S : Finset (Fin m)) :
    let μ := fun _ : Fin m => standardPair
    let E := fun i:Fin m=>crosses (lower m i) (lower m (i.val+1)) (cen i) (s i)
    let W := fun i=> (∫ z in E i, standardPair.real
        (Prod.mk z ⁻¹' randomCap (lower m i) (lower m (i.val+1)) (cen i) o (s i))
                      ∂standardPair)/standardPair.real (E i)
    |((Measure.pi μ).prod standardPair).real (labelEvent (pos m) cen s o S) -
      HullCalibration.pattern S (fun i=>standardPair.real (E i)) *
        (standardPair.real {y | o+y∈core m} + ∑ i∈S,W i)| ≤
      (S.card+2:ℝ)*(Measure.pi μ).real (outside cen s) := by
  have ne (i:Fin m) : lower m i ≠ lower m (i.val+1) := by
    intro h;have k:=congrArg Prod.fst h;simp [lower] at k
  have sec (z) (good:z∉outside cen s) := by
    have g : ∀i:Fin m, z∈
        {x : Fin m→Point | |(cen i+s i • x i).1-(middle m i).1|≤1/(m+1:ℝ)} ∩
        {x : Fin m→Point | |(cen i+s i • x i).2-(middle m i).2|≤1} := by
      simpa [outside] using good
    exact section_probability hm cen s o S z (fun i=>(g i).1) (fun i=>(g i).2)
  simpa only [core_range] using
    (fixed_vertex_probability (pos m) (fun i:Fin m=>lower m i) (fun i:Fin m=>lower m (i.val+1))
      cen s positive ne o S (outside cen s) (outside_meas cen s) sec)

theorem outside_probability {m : ℕ} (cen : Fin m→Point) (s : Fin m→ℝ)
    (q : ℕ) (hq:0<q)
    (hx:∀i,|(cen i).1-(middle m i).1| + |s i| *(q+2:ℝ) ≤ 1/(m+1:ℝ))
    (hy:∀i,|(cen i).2-(middle m i).2| + |s i| *(q+2:ℝ) ≤ 1) :
    (Measure.pi (fun _ : Fin m=>standardPair)).real (outside cen s) ≤ (m:ℝ)/2^q := by
  let : IsProbabilityMeasure standardPair := inferInstanceAs
    (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  have incl : outside cen s ⊆ {z : Fin m→Point | ∃ i,z i∉HullJitterTail.cube q} := by
    intro z bad
    by_contra! mem
    apply bad
    apply mem_iInter.mpr
    intro i
    have here : z i ∈ HullJitterTail.cube q := by
      by_contra no;exact mem ⟨i,no⟩
    have coord (a b u t : ℝ) (hu:|u|≤(q+2:ℝ)) :
        |a+t*u-b| ≤ |a-b| + |t| *(q+2:ℝ) := by
      rw [show a+t*u-b=(a-b)+t*u by ring]
      exact (abs_add_le ..).trans (by rw [abs_mul];gcongr)
    exact ⟨(coord _ _ _ _ (abs_le.mpr ⟨here.1.1.le,here.1.2⟩)).trans (hx i),
           (coord _ _ _ _ (abs_le.mpr ⟨here.2.1.le,here.2.2⟩)).trans (hy i)⟩
  exact (measureReal_mono incl).trans (by simpa using HullJitterTail.many (I:=Fin m) q hq)

end MostLikelyDelaunay.HullLabelEvent

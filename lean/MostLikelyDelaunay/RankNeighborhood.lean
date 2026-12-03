-- Supports "Counting labelled triangulations and breaking ties by perturbing the centres" in the paper.
import MostLikelyDelaunay.RankPerturb
import MostLikelyDelaunay.RankParabola

namespace MostLikelyDelaunay.RankNeighborhood
open TieWitness RationalMode TypeMaximum Reduction TypeClassifier
open RankPerturb LineDensity Set Filter
open scoped Topology

theorem centre (n : ℕ) : classify (sites (means n)) = some (Fallback.faces n) := by
  let k : ℝ := ((n.factorial:ℝ)^3)⁻¹
  have nz : k≠0 := by dsimp [k]; positivity
  have ident := GaussianFourEvent.classifier_frame (Fallback.sites n) nz (0,0)
  change classify (fun i=>(k*(Fallback.sites n i).1+0,k*(Fallback.sites n i).2+0))=_ at ident
  rw [←RankParabola.classification]
  refine Eq.trans (congrArg classify ?_) ident
  funext i
  simp only [sites,means,Fin.append_left,Fin.append_right,Fallback.sites,Fallback.x,Fallback.curve,add_zero,k,div_eq_mul_inv,mul_comm]

theorem preserve {n} {a : Vector (n+n)} {F : Faces n} (read : classify (sites a)=some F)
    {W : Set (Faces n)} {factor cap : ℝ}
    (better : ∀ t∈W, prob a F < prob a t ∧ prob a F < factor*prob a t)
    (ceiling : ∀ t, prob a t<cap) {U : Set (Vector (n+n))} (nearby : U∈𝓝 a) :
    ∃ q : Fin (n+n)→ℚ, let b : Vector (n+n) := fun i=>(q i : ℝ)
      b∈U ∧ classify (sites b)=some F ∧
      (∀ t∈W, prob b F < prob b t ∧ prob b F < factor*prob b t) ∧
      (∀ t, prob b t<cap) ∧
      ∃ t∈types n, ∀ s∈types n,s≠t → prob b s<prob b t := by
  classical
  have gen := (RankIncidence.sites_of_face read).1
  have cont (T : Faces n) : Continuous (fun x : Vector (n+n)=>prob x T) :=
    TieContinuity.continuous_event (TieWitness.measurable_event _)
  have points : Continuous (@sites n) :=
    continuous_pi fun i=>(continuous_apply _).prodMk (continuous_apply _)
  have cls : ∀ᶠ b in 𝓝 a, classify (sites b)=some F := by
    rw [← read]
    exact (GeometryNeighborhood.neighborhood (sites a) gen.1 gen.2).filter_mono points.continuousAt
  have bounds : ∀ᶠ b in 𝓝 a, ∀ t,prob b t<cap :=
    Filter.eventually_all.mpr fun t=>(cont t).continuousAt.eventually_lt continuousAt_const (ceiling t)
  have scores : ∀ᶠ b in 𝓝 a, ∀ t : W, prob b F<prob b t.val ∧ prob b F<factor*prob b t.val := by
    apply Filter.eventually_all.mpr
    intro t
    exact ((cont F).continuousAt.eventually_lt (cont t.val).continuousAt (better t t.property).1).and
      ((cont F).continuousAt.eventually_lt (continuous_const.mul (cont t.val)).continuousAt (better t t.property).2)
  have orig : ∀ᶠ b in 𝓝 a, b∈U := nearby
  have atA := orig.and (cls.and (scores.and bounds))
  obtain ⟨V,sub,isOpen,here⟩ := mem_nhds_iff.mp atA
  obtain ⟨q,hq,_,mode⟩ := rational_unique isOpen ⟨a,here⟩
  obtain ⟨u,cl,sc,bc⟩ := sub hq
  exact ⟨q,u,cl,fun t ht=>sc ⟨t,ht⟩,bc,mode⟩

end MostLikelyDelaunay.RankNeighborhood

-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.Suitable
import MostLikelyDelaunay.ExceptionalEvents
import MostLikelyDelaunay.StabilityTuning
import MostLikelyDelaunay.GeometryFieldSigns

namespace MostLikelyDelaunay.SingleSchedule
open MeasureTheory GridEdgeListProducer GridSparseLabels SingleConstruction Enumerated CandidateTemplate Probability
open GeometryLabels
open scoped ENNReal InnerProductSpace

structure Constants where
  exponent : ℚ
  c : ℚ
  d : ℚ
  K : ℕ
  a : ℕ
  density : ℕ
  tailC : ℕ
  tailPower : ℚ

private theorem frac {q : ℚ} (h : 0<q) : (q:ℝ)=(q.num.natAbs:ℝ)/q.den := by
  have num : 0≤q.num := (Rat.num_pos.mpr h).le
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast num : 0≤(q.num:ℝ))]
  exact_mod_cast q.num_div_den.symm

def bound (F : Constants) (raw : List Arc) :=
  let z:=F.c*Enumerated.scale (F.K*Nat.clog 2 (Suitable.budget raw+1))/2
  IntegerCutoff.compute F.a F.exponent.num.natAbs F.exponent.den z.num.natAbs z.den

def beta (F : Constants) (raw : List Arc) := Suitable.threshold F.c F.d F.K (Suitable.budget raw)

theorem bound_eq (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) (raw : List Arc) :
    bound F raw=Suitable.limit F.exponent F.c F.K F.a (Suitable.budget raw) := by
  let z:=F.c*Enumerated.scale (F.K*Nat.clog 2 (Suitable.budget raw+1))/2
  have hz : 0<z := by dsimp only [z,Enumerated.scale];positivity
  have num {q:ℚ} (h : 0<q) : 0<q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr h).ne'
  have e:=IntegerCutoff.compute_eq_cutoff F.a _ _ _ _ (num he) F.exponent.pos (num hz) z.pos
  rw [←frac he,←frac hz] at e
  simpa only [bound,Suitable.limit,z,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,cast_scale] using e

def count {raw : List Arc} (A : Template raw) (cap : ℕ) := Fintype.card (Σ _ : Block cap,Cells A.D)
def tolerance {raw : List Arc} (F : Constants) (A : Template raw) :=
  let M:=count A (bound F raw)
  beta F raw/(16*F.density*M*2^M)
def index (F : Constants) (raw : List Arc) := StabilityTuning.index F.tailC F.tailPower (beta F raw) (sites raw (bound F raw)).length
def large (s : ℕ) : Set ℂ := {z | (2:ℝ)^s<‖z‖}

noncomputable def exceptional {raw : List Arc} {cap : ℕ} (A : Template raw)
    (τ σ : ℚ) (cent : Label (sites raw cap)→GridCurves.Point) : Set (Label (sites raw cap)→ℂ) :=
  {x | ∃ b q, |GeometryFieldSigns.score A.contacts (@t cap) u field (label A) b x q|≤(τ:ℝ)} ∪
  {x | ¬StabilityFaces.NoCollinear (Mode.design cent σ x)}

structure Valid (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ] : Prop where
  exponent_pos : 0<F.exponent
  c_pos : 0<F.c
  density_pos : 0<F.density
  dominates : μ≤ENNReal.ofReal (F.density:ℝ) • volume
  tail_pos : 0<F.tailPower
  tailBound : ∀ j : ℕ,1≤j → ν.real {x | (2:ℝ)^j<‖x‖}≤F.tailC/(j:ℝ)^(F.tailPower:ℝ)
  block : ∀ raw : List Arc,∀ A : Template raw, Degree raw → Simple raw → Fin (names raw).length →
    0<beta F raw ∧ beta F raw≤1/2 ∧ ∃ b : Block (bound F raw),Suitable.CertifiedBlock A μ b (beta F raw)

theorem from_law (ν : Measure ℂ) [IsProbabilityMeasure ν] {f : ℂ→ℝ} (hm : Measurable f)
    (pos : ∀ z,0≤f z) {K : ℝ} (cap : ∀ z,f z≤K) (radial : ∀ z w : ℂ, ‖z‖=‖w‖ → f z=f w)
    (density : ν=volume.withDensity (fun z=>ENNReal.ofReal (f z)))
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) :
    ∃ (F : Constants) (μ : Measure ℝ) (pμ : IsProbabilityMeasure μ),
      (∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ) ∧ @Valid F ν _ μ pμ := by
  obtain ⟨μ,pμ,γ,_,law,family⟩:=radial_family ν hm pos cap radial density tail
  let := pμ
  obtain ⟨e,c,d,k,a,he,hc,_,good⟩:=Suitable.constants μ family
  obtain ⟨G,hG,dom⟩:=ExceptionalEvents.density_bound ν μ law hm pos cap radial density
  obtain ⟨C,_,power,hp,env⟩:=tail
  let F : Constants:=⟨e,c,d,k,a,G,C,power⟩
  refine ⟨F,μ,pμ,law,he,hc,hG,dom,hp,env,?_⟩
  intro raw A deg sim v
  rw [bound_eq F he hc raw]
  exact good raw A deg sim v

theorem budgets {raw : List Arc} (A : Template raw) (F : Constants) (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : Valid F ν μ)
    (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume)
    (deg : Degree raw) (sim : Simple raw) (v : Fin (names raw).length) :
    let cap:=bound F raw
    let τ:=tolerance F A
    let β:=beta F raw
    let s:=index F raw
    0<τ ∧ τ≤1 ∧ 0<β ∧ β≤1/2 ∧
      (∃ b : Block cap,Suitable.CertifiedBlock A μ b β) ∧
      256*(Fintype.card (Label (sites raw cap)):ℝ)*ν.real (large s)≤β ∧
      ∀ cent : Label (sites raw cap)→GridCurves.Point,∀ σ : ℚ,0<σ →
      (Measure.pi (fun _ : Label (sites raw cap)=>ν)).real (exceptional A τ σ cent)≤(β:ℝ)/(8*2^count A cap) := by
  classical
  intro cap τ β s
  obtain ⟨hb,clip,b,cert⟩:=V.block raw A deg sim v
  let q : Cells A.D:=.inl ⟨v,marked A.D A.contacts v⟩
  have hi : 0<Fintype.card (Label (sites raw cap)) := Fintype.card_pos_iff.mpr ⟨(chart A b q).vertex 0⟩
  have hM : 0<Fintype.card (Σ _ : Block cap,Cells A.D) := Fintype.card_pos_iff.mpr ⟨⟨b,q⟩⟩
  have each (b : Block cap) : Function.Injective (label A b) := by
    intro p q e
    have h : (⟨b,p⟩ : Σ _ : Block cap,Slots A.D)=⟨b,q⟩ := distinct A cap e
    exact congrArg Sigma.snd h
  obtain ⟨ht,_,_,_,rare⟩:=ExceptionalEvents.budgets A.contacts ν μ law V.density_pos V.dominates tail ac
    (@t cap) u (fun b=>(field b:ℝ)) (label A) each hi hM hb
  have g : (1:ℚ)≤F.density := by exact_mod_cast V.density_pos
  have m : (1:ℚ)≤count A cap := by exact_mod_cast hM
  have den : (1:ℚ)≤16*F.density*count A cap*2^count A cap := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ (by norm_num))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) g) m
  have clipT : τ≤1 := (div_le_one (zero_lt_one.trans_le den)).2 ((le_trans clip (by norm_num)).trans den)
  have npos : 0<(sites raw cap).length := by simpa only [Fintype.card_fin] using hi
  have cutoff:=StabilityTuning.index_spec ν norm F.tailC V.tail_pos hb _ npos V.tailBound
  refine ⟨ht,clipT,hb,clip,⟨b,cert⟩,?_,?_⟩
  · simpa only [large,s,index,β,cap,Fintype.card_fin] using cutoff.2.1
  · intro cent σ hs
    exact rare (fun i=>GridCurves.realPoint (cent i)) (by exact_mod_cast hs.ne' : (σ:ℝ)≠0)

end MostLikelyDelaunay.SingleSchedule

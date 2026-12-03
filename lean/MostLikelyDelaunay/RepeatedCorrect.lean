-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.DictOracle
import MostLikelyDelaunay.ProbSemantic
import MostLikelyDelaunay.ScheduleParams
import MostLikelyDelaunay.ScheduleFront
import MostLikelyDelaunay.Specification

namespace MostLikelyDelaunay.RepeatedCorrect
open SingleSchedule GraphShape Reduction RadialCorrectness RepeatedSchedule
open GeomTable ProbSemantic MeasureTheory GridSparseLabels
open scoped InnerProductSpace

def parameters (F : Constants) (k : ℕ) (g : Graph) :=
  plan F k (Suitable.budget g.raw) (bound F g.raw)
def code (F : Constants) (k : ℕ) (g : Graph) := key (bound F g.raw) (parameters F k g).reps

def semantic (F : Constants) (k : ℕ) (g : Graph) : Instance :=
  if g.raw=[] then empty else geometric F (template g) (code F k g) (target (parameters F k g).h)

def dictionary (F : Constants) (k : ℕ) (g : Graph) :=
  if g.raw=[] then [] else DictOracle.dictionary (template g) (List.finRange (table (code F k g)).length)

def Supports (F : Constants) (k : ℕ) (ratio : ℕ→ℝ) : Prop :=
  ∀ m cap n, n≤12*(plan F k m cap).reps*cellsBound m cap+4 →
    (target (plan F k m cap).h:ℝ)≤ratio n

attribute [local irreducible] GeomTable.sites GeomTable.table SingleSchedule.bound
  GraphShape.template Original.maximum GridSparseLabels.names

theorem analytic (F : Constants) (k : ℕ) (ratio : ℕ→ℝ) (fits : Supports F k ratio)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (V : Valid F ν μ) (law : ∀ w : ℂ,‖w‖=1 → MeasurePreserving (fun z=>inner ℝ w z) ν μ)
    (tail : LogConfinement.TailLaw (LogConfinement.tail ν norm)) (ac : ν≪volume)
    (g : Graph) : ProbSemantic.Correct ν g.raw (ratio (semantic F k g).n) (semantic F k g) := by
  unfold semantic
  split
  · next h =>
    have e:=empty_correct ν ((Specification.no_vertices _).2 h)
    obtain ⟨T,m⟩:=exists_mode ν empty.centres
    exact ⟨e.1,e.2.1,fun _ _=>e.2.2 T m⟩
  · next h =>
    let A:=template g
    let m:=Suitable.budget g.raw
    let b:=bound F g.raw
    let p:=parameters F k g
    let v:Fin (names g.raw).length:=⟨0,Nat.pos_of_ne_zero (mt (Specification.no_vertices _).1 h)⟩
    obtain ⟨hb,_,_,_⟩:=V.block g.raw A g.degree g.simple v
    have hc:=ScheduleParams.target_positive p.h
    have half:=ScheduleParams.target_half (ScheduleFront.exponent_pos F k m b)
    have good:=ProbSemantic.nonempty_correct F A p.reps (target p.h) ν μ V law tail ac g.degree g.simple v hc
      (half.trans (by norm_num)) (repeat_budget F k m b hb)
    let Q:=geometric F A (code F k g) (target p.h)
    have size : Q.n≤12*p.reps*cellsBound m b+4 := by
      have size:=GeomSize.replicated_sites_le A b p.reps
      have cn:=RepeatedSchedule.count_le A b
      have mul:=Nat.mul_le_mul_left (8*p.reps) cn
      change (sites g.raw (key b p.reps)).length≤_
      rw [←Nat.mul_assoc] at size
      have coeff:=Nat.mul_le_mul_right (cellsBound m b) (Nat.mul_le_mul_right p.reps (by decide : 8≤12))
      exact size.trans (Nat.add_le_add_right (mul.trans coeff) 4)
    have le:=fits m b Q.n size
    refine ⟨good.1,good.2.1,fun T qualified=>good.2.2 T (fun u=>?_ )⟩
    exact (mul_le_mul_of_nonneg_right le measureReal_nonneg).trans (qualified u)

end MostLikelyDelaunay.RepeatedCorrect

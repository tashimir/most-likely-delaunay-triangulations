-- Supports "Hardness for elliptical laws with bounded projection densities" in the paper.
import MostLikelyDelaunay.ScheduleFront

namespace MostLikelyDelaunay.RepeatedSchedule
open SingleSchedule

theorem choose_constant (c : ℝ) (hc : 0<c) :
    ∃ k : ℕ, 1≤k ∧ ∀ (F : Constants) (m cap : ℕ), (target (plan F k m cap).h:ℝ)≤c := by
  obtain ⟨j,hj⟩:=exists_nat_gt (1/c)
  refine ⟨j+1,by omega,fun F m cap=>?_⟩
  let X:=base F m cap
  let H:=(plan F (j+1) m cap).h
  have two : 2≤X:=by
    change 2≤64*(_+1)*(_+1)
    exact (by decide : 2≤64*1*1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 64 (Nat.le_add_left 1 _)) (Nat.le_add_left 1 _))
  have eh : j≤H := by
    have z:=Nat.lt_two_pow_self (n:=j+1)
    have comp:=Nat.pow_le_pow_left two (j+1)
    change j≤X^(j+1);omega
  have big : j≤2^H:=eh.trans (Nat.lt_two_pow_self (n:=H)).le
  have comp : 1/c ≤ (2:ℝ)^H := hj.le.trans (by exact_mod_cast big)
  rw [target_cast]
  change 1/(2:ℝ)^H≤c
  exact (div_le_iff₀ (by positivity)).2 (by
    have h:=(div_le_iff₀ hc).1 comp
    simpa only [mul_comm] using h)

end MostLikelyDelaunay.RepeatedSchedule

-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.AmplificationSize
import MostLikelyDelaunay.ParamFront
import MostLikelyDelaunay.PolynomialBounds

namespace MostLikelyDelaunay.RepeatedSchedule
open SingleSchedule CandidateTemplate GridEdgeListProducer FaceCost FaceCost.Code BitArithmeticWords
open ParamArithmetic ParamSchedule
open scoped ParamArithmetic

structure Plan where
  h : ℕ
  reps : ℕ

def cellsBound (m cap : ℕ) := 13*(cap+1)^3*m
def denominator (F : Constants) (m : ℕ) := ((margin F).val m).2+1
def base (F : Constants) (m cap : ℕ) := 64*(denominator F m+1)*(cellsBound m cap+1)

def plan (F : Constants) (k m cap : ℕ) : Plan :=
  let h:=(base F m cap)^k
  ⟨h,(h+4)*denominator F m⟩

def target (h : ℕ) : ℚ := 1/2^h

theorem target_cast (h : ℕ) : ((target h:ℚ):ℝ)=1/2^h := by simp [target]

theorem count_le {raw : List Arc} (A : Template raw) (cap : ℕ) :
    count A cap ≤ cellsBound (Suitable.budget raw) cap := by
  rw [CapSize.exact_count]
  apply Nat.mul_le_mul (Enumerated.size cap)
  exact A.size.trans (by unfold Suitable.budget;omega)

private theorem inverse_loss (F : Constants) (m : ℕ) (hp : 0<Suitable.threshold F.c F.d F.K m) :
    1 ≤ (denominator F m:ℝ)*(Suitable.threshold F.c F.d F.K m:ℝ) := by
  let ab:=(margin F).val m
  have same := beta_exact F m hp
  change (ab.1:ℚ)/ab.2=Suitable.threshold F.c F.d F.K m at same
  have positive : (0:ℚ)<ab.1/ab.2 := same.symm ▸ hp
  have a : 0<ab.1 := by by_contra! z;rw [Nat.eq_zero_of_le_zero z] at positive;norm_num at positive
  have b : 0<ab.2 := by by_contra! z;rw [Nat.eq_zero_of_le_zero z] at positive;norm_num at positive
  have bpos : (0:ℝ)<ab.2:=by exact_mod_cast b
  have ae : (1:ℝ)≤ab.1:=by exact_mod_cast a
  have val : (Suitable.threshold F.c F.d F.K m:ℝ)=(ab.1:ℝ)/ab.2:=by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun z:ℚ=>(z:ℝ)) same.symm
  have one : 1≤(ab.2:ℝ)*((ab.1:ℝ)/ab.2) := by
    calc 1≤(ab.1:ℝ):=ae
         _=(ab.2:ℝ)*((ab.1:ℝ)/ab.2):=by field_simp
  change 1≤((ab.2+1:ℕ):ℝ)*_
  rw [val]
  exact one.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ ab.2) (div_nonneg (by positivity) bpos.le))

theorem repeat_budget (F : Constants) (k m cap : ℕ) (hp : 0<Suitable.threshold F.c F.d F.K m) :
    let p:=plan F k m cap
    Real.log (1/(target p.h:ℝ))+4 ≤ (p.reps:ℝ)*(Suitable.threshold F.c F.d F.K m:ℝ) := by
  intro p
  have d:=inverse_loss F m hp
  have h:=AmplificationSize.dyadic_log p.h
  rw [target_cast]
  apply h.trans
  change _≤(((p.h+4)*denominator F m : ℕ):ℝ)*_
  push_cast
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) d

theorem positive (F : Constants) (k m cap : ℕ) : 0<(plan F k m cap).reps := by
  change 0<(_+4)*(_+1)
  positivity

theorem choose_degree {ε : ℝ} (hε : 0<ε) (lε : ε<1) :
    ∃ k : ℕ, 1≤k ∧ ∀ F m cap n,
      n≤12*(plan F k m cap).reps*cellsBound m cap+4 →
      (target (plan F k m cap).h:ℝ)≤(2:ℝ)^(-(n:ℝ)^(1-ε)) := by
  obtain ⟨k,hk,choice⟩:=AmplificationSize.decaying_factor hε lε 1
  refine ⟨k,hk,fun F m cap n sites=>?_⟩
  let D:=denominator F m
  let U:=cellsBound m cap
  let X:=base F m cap
  let H:=X^k
  have xb : X=64*(D+1)*(U+1):=rfl
  have x1 : 1≤X := Nat.succ_le_of_lt (by rw [xb];positivity)
  have h1 : 1≤H:=Nat.one_le_pow _ _ x1
  have h4 : H+4≤5*H:=by omega
  have start : n≤12*((H+4)*D)*U+4:=sites
  have prod:=Nat.mul_le_mul_right U (Nat.mul_le_mul_left 12 (Nat.mul_le_mul_right D h4))
  have enough : n≤X^(k+1) := by
    rw [pow_succ]
    change n≤H*X
    rw [xb]
    calc
      n≤12*(5*H*D)*U+4:=start.trans (Nat.add_le_add_right prod 4)
      _≤H*(64*(D+1)*(U+1)) := by nlinarith only [h1,Nat.zero_le (H*D*U),Nat.zero_le (H*U),Nat.zero_le (H*D)]
  have z:=choice x1 enough
  rw [target_cast]
  change 1/(2:ℝ)^H≤_
  have cast : (X:ℝ)^k=(H:ℝ):= (Nat.cast_pow _ _).symm
  rw [cast] at z
  simpa only [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,one_div] using z

def cellsCode : Code (ℕ×ℕ) ℕ := mulN (mulN (constC 13) (powN (addN sndC (constC 1)) 3)) fstC
def denCode (F : Constants) : Code (ℕ×ℕ) ℕ := addN (right (compose (margin F) fstC)) (constC 1)
def baseCode (F : Constants) : Code (ℕ×ℕ) ℕ :=
  mulN (mulN (constC 64) (addN (denCode F) (constC 1))) (addN cellsCode (constC 1))
def program (F : Constants) (k : ℕ) : Code (ℕ×ℕ) (ℕ×ℕ) :=
  let h:=powN (baseCode F) k
  pair h (mulN (addN h (constC 4)) (denCode F))

theorem evaluated (F : Constants) (k m cap : ℕ) :
    (program F k).val (m,cap)=((plan F k m cap).h,(plan F k m cap).reps) := by
  have co : cellsCode.val (m,cap)=cellsBound m cap := by
    change 13*(powN (addN sndC (constC 1) : Code (ℕ×ℕ) ℕ) 3).val (m,cap)*m=_
    rw [powN_val];rfl
  have de : (denCode F).val (m,cap)=denominator F m:=rfl
  have ba : (baseCode F).val (m,cap)=base F m cap := by
    change 64*((denCode F).val (m,cap)+1)*(cellsCode.val (m,cap)+1)=_
    rw [co,de]
    rfl
  change ((powN (baseCode F) k).val (m,cap),((powN (baseCode F) k).val (m,cap)+4)*(denCode F).val (m,cap))=_
  rw [powN_val,ba,de];rfl

theorem cost (F : Constants) (k : ℕ) : ∃ c d : ℕ,∀ m cap,
    (plan F k m cap).h+(plan F k m cap).reps+(program F k).cost (m,cap)≤c*(m+cap+4)^d := by
  obtain ⟨c,d,h⟩:=(program F k).cap.power
  refine ⟨c,d,fun m cap=>?_⟩
  have v:=((program F k).valid (m,cap)).trans (h _)
  rw [evaluated] at v
  change (plan F k m cap).h+1+((plan F k m cap).reps+1)+1+_≤c*(m+1+(cap+1)+1+1)^d at v
  rw [show m+1+(cap+1)+1+1=m+cap+4 by omega] at v
  omega

end MostLikelyDelaunay.RepeatedSchedule

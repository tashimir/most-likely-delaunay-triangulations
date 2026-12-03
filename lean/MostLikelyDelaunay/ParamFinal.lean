-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ParamSchedule
import MostLikelyDelaunay.ParamLogBits

set_option maxHeartbeats 800000

namespace MostLikelyDelaunay.ParamFinal
open ParamArithmetic ParamBinary ParamSchedule
open FaceCost FaceCost.Code SingleSchedule CandidateTemplate GridEdgeListProducer Enumerated
open scoped ParamArithmetic

abbrev Input := ℕ×ℕ×ℕ×ℕ×ℕ
def budget : Code Input ℕ := fstC
def cells : Code Input ℕ := left sndC
def sitesN : Code Input ℕ := left (right sndC)
def completion : Code Input ℕ := left (right (right sndC))
def cap : Code Input ℕ := right (right (right sndC))

def tau (F : Constants) : Code Input ℚ :=
  let M:=compose natRat cells
  let den:=mul (mul (constC (16*(F.density:ℚ))) M) (compose (rationalPower 2) cells)
  divQ (compose (betaCode F) budget) den

def sIndex (F : Constants) := compose (indexCode F) (pair budget sitesN)

def sig (F : Constants) : Code Input ℚ :=
  let B:=mulN (constC 100) (addN completion (constC 1))
  let BR:=addN (sIndex F) (constC 2)
  let BT:=addN (addN cap (compose inverseLog (tau F))) (constC 1)
  let E:=addN (addN (addN (addN (addN B B) BR) BR) BT) (constC 10)
  compose (rationalPower (1/2)) E

def process (F : Constants) := pair (sig F) (tau F)

def dataWith {raw : List Arc} (F : Constants) (A : Template raw) (B : ℕ) : Input :=
  let b:=bound F raw
  (Suitable.budget raw,count A b,(Enumerated.sites raw b).length,B,b)

def data {raw : List Arc} (F : Constants) (A : Template raw) : Input :=
  let b:=bound F raw
  dataWith F A (CompletionTheorem.bitTime (P raw b) (S raw b))

private theorem tau_at (F : Constants) (m M n B b : ℕ) (hb : 0<Suitable.threshold F.c F.d F.K m) :
    (tau F).val (m,M,n,B,b)=Suitable.threshold F.c F.d F.K m/(16*(F.density:ℚ)*M*2^M) := by
  change (betaCode F).val m / (16*(F.density:ℚ)*M*(rationalPower 2).val M) = _
  rw [rationalPower_val,beta_exact F m hb]

private theorem index_at (F : Constants) (m M n B b : ℕ) (hg : 0<F.tailPower) (hn : 0<n)
    (hb : 0<Suitable.threshold F.c F.d F.K m) :
    (sIndex F).val (m,M,n,B,b)=StabilityTuning.index F.tailC F.tailPower (Suitable.threshold F.c F.d F.K m) n := by
  change (indexCode F).val (m,n)=_
  exact index_exact F hg m n hn hb

private theorem sig_at (F : Constants) (m M n B b : ℕ) :
    (sig F).val (m,M,n,B,b) =
    StabilityPrecision.dyadic B ((sIndex F).val (m,M,n,B,b)+2)
      (WorkingPrecision.bits b ((tau F).val (m,M,n,B,b))) := by
  let i : Input:=(m,M,n,B,b)
  let u:=100*(B+1)
  change (rationalPower (1/2)).val (u+u+((sIndex F).val i+2)+((sIndex F).val i+2)+
     (b+Nat.clog 2 (RationalClearance.height ((tau F).val i)⁻¹)+1)+10)=_
  rw [rationalPower_val]
  change (1/2:ℚ)^_ = 1/2^_
  rw [div_pow,one_pow];rfl

attribute [local irreducible] Suitable.budget count Enumerated.sites SingleSchedule.bound Enumerated.table
   index StabilityTuning.index WorkingPrecision.bits StabilityPrecision.dyadic

theorem correct_with_B {raw : List Arc} (F : Constants) (A : Template raw) (B : ℕ) (hg : 0<F.tailPower)
    (hn : 0<(Enumerated.sites raw (bound F raw)).length) (hb : 0<beta F raw) :
    (process F).val (dataWith F A B) =
    (StabilityPrecision.dyadic B (index F raw+2) (WorkingPrecision.bits (bound F raw) (tolerance F A)),tolerance F A) := by
  let m:=Suitable.budget raw
  let b:=bound F raw
  let M:=count A b
  let n:=(Enumerated.sites raw b).length
  have t : (tau F).val (m,M,n,B,b)=tolerance F A := tau_at F m M n B b hb
  have s : (sIndex F).val (m,M,n,B,b)=index F raw := by
    unfold index;exact index_at F m M n B b hg hn hb
  change ((sig F).val (m,M,n,B,b),(tau F).val (m,M,n,B,b))=_
  rw [sig_at,t,s]

theorem correct {raw : List Arc} (F : Constants) (A : Template raw) (hg : 0<F.tailPower)
    (hn : 0<(Enumerated.sites raw (bound F raw)).length) (hb : 0<beta F raw) :
    (process F).val (data F A) =
      (Prepared.sigma raw (bound F raw) (index F raw) (tolerance F A),tolerance F A) :=
  correct_with_B F A _ hg hn hb

theorem cost (F : Constants) : ∃ C d : ℕ,∀ m M n B b : ℕ,
    let input : Input:=(m,M,n,B,b)
    width ((process F).val input)+(process F).cost input≤C*(m+M+n+B+b+10)^d := by
  obtain ⟨C,d,h⟩:=(process F).cap.power
  refine ⟨C,d,fun m M n B b=>?_⟩
  let i : Input:=(m,M,n,B,b)
  exact ((process F).valid i).trans ((h (width i)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (by change m+1+(M+1+(n+1+(B+1+(b+1)+1)+1)+1)+1+1≤_;omega) d)))

end MostLikelyDelaunay.ParamFinal

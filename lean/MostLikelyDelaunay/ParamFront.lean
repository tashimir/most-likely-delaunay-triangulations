-- Supports "Escaping sites and the probability bound on unaffected blocks" in the paper.
import MostLikelyDelaunay.ParamSchedule

namespace MostLikelyDelaunay.ParamFront
open ParamArithmetic ParamSchedule
open FaceCost FaceCost.Code SingleSchedule GridEdgeListProducer GridSparseLabelBits
open BitArithmeticWords
open scoped ParamArithmetic

def budget : Code (ℕ×ℕ) ℕ :=
  addN (addN (mulN (constC 96643) (powN (addN fstC (constC 1)) 3)) sndC) (constC 1)

def program (F : Constants) := pair budget (compose (capCode F) budget)

def run (F : Constants) (raw : List Arc) : Meter (ℕ×ℕ) :=
  let labels:=compress raw
  let n:=labels.val.1.length
  let m:=raw.length
  let p:=program F
  ⟨p.val (n,m),labels.cost+4*(inputBits raw+n+m+1)+p.cost (n,m)⟩

theorem correct (F : Constants) (he : 0<F.exponent) (hc : 0<F.c) (raw : List Arc) :
    (run F raw).val=(Suitable.budget raw,bound F raw) := by
  obtain ⟨a,_⟩:=compressed raw
  change (program F).val ((compress raw).val.1.length,raw.length)=_
  rw [a]
  let n:=(GridSparseLabels.names raw).length
  have eb : budget.val (n,raw.length)=Suitable.budget raw := by
    change 96643*(powN (addN fstC (constC 1)) 3).val (n,raw.length)+raw.length+1=_
    rw [powN_val,Suitable.budget,(GridSparsePipeline.input_fits raw).2.2];rfl
  change (budget.val (n,raw.length),(capCode F).val (budget.val (n,raw.length)))=_
  rw [eb,cap_exact F he hc]

theorem polynomial (F : Constants) : ∃ C d : ℕ,∀ raw : List Arc,
    width (run F raw).val+(run F raw).cost≤C*(inputBits raw+1)^d := by
  let q:FaceCost.P:=.plus (.times (.k 3) .var) (.k 3)
  let p:FaceCost.P:=.plus (.plus (.times (.k 50) (powP (.plus .var (.k 1)) 3)) (.times (.k 4) (.plus (.times (.k 4) .var) (.k 1)))) (.comp (program F).cap q)
  obtain ⟨C,k,bnd⟩:=p.power
  refine ⟨C,k,fun raw=>?_⟩
  obtain ⟨shape,t⟩:=compressed raw
  let n:=(GridSparseLabels.names raw).length
  let m:=raw.length
  let w:=inputBits raw
  have a:=GridSparsePipeline.input_fits raw
  have nle:n≤2*w:=a.2.1
  have mle:m≤w:=a.1
  have rank:width (n,m)≤q.atN w := by change n+1+(m+1)+1≤3*w+3;omega
  have r:=((program F).valid (n,m)).trans ((program F).cap.monotone rank)
  change width ((program F).val ((compress raw).val.1.length,raw.length))+
    ((compress raw).cost+4*(inputBits raw+(compress raw).val.1.length+raw.length+1)+(program F).cost ((compress raw).val.1.length,raw.length))≤_
  rw [shape]
  apply Nat.le_trans _ (bnd w)
  change width ((program F).val (n,m))+((compress raw).cost+4*(w+n+m+1)+(program F).cost (n,m))≤
    50*(powP (.plus .var (.k 1)) 3).atN w+4*(4*w+1)+(program F).cap.atN (q.atN w)
  rw [powP_at]
  change (compress raw).cost≤50*(w+1)^3 at t
  change width ((program F).val (n,m))+((compress raw).cost+4*(w+n+m+1)+(program F).cost (n,m))≤
    50*(w+1)^3+4*(4*w+1)+(program F).cap.atN (q.atN w)
  omega

end MostLikelyDelaunay.ParamFront

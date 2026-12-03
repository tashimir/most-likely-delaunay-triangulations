-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.SyntaxFilter
import MostLikelyDelaunay.CoinsPolyNative
import MostLikelyDelaunay.ScheduleFront

namespace MostLikelyDelaunay.PolynomialBudget
open WordMachine Registers RegisterLink TMTable CoinsPoly
open CoinsFuel FaceCost GraphScan GridEdgeListProducer

private def emitter : Code 0 13 := fun _ h=>(h 12).map (fun b=>
    ⟨0,array (op (power:=.pop)) .keep,some b⟩)

private theorem emits (p : ℕ) (x r o : Word) : Steps emitter p (image 0 (clean x r p) o)
    (image 0 (clean x r 0) (List.replicate p true++o)) := by
  induction p generalizing o with
  | zero=>exact .done _
  | succ p ih=>
    apply Steps.more (i:=⟨0,array (op (power:=.pop)) .keep,some true⟩) rfl
    have e : advance (image (0:State 0) (clean x r (p+1)) o)
        ⟨0,array (op (power:=.pop)) .keep,some true⟩=image 0 (clean x r p) (true::o) := by
      unfold advance image
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [e,List.replicate_succ']
    simpa only [List.append_assoc,List.singleton_append] using ih (true::o)

private def joined (p : P) := link (evaluator p).program emitter (fun _=>0)
private def time (p : P) := P.plus (evaluator p).cap (.k 1)
def lengthMachine (p : P) := Driver.machine (k:=11) (joined p) (time p)

theorem unary_polynomial (p : P) (x r : Word) :
    (execute (lengthMachine p) x r).val=List.replicate (p.atN x.length) true := by
  apply Driver.execute_program (joined p) (time p) (fun a _=>List.replicate (p.atN a.length) true)
  intro a b
  obtain ⟨n,q,hn,first,stop⟩:=evaluate p a b []
  let m:=p.atN a.length
  have h:=sequence (evaluator p).program emitter (fun _=>0) first stop (emits m a b [])
  have final:=finish (evaluator p).program emitter (fun _=>0) _ (show action emitter (image 0 (clean a b 0) (List.replicate m true++[]))=none by rfl)
  refine ⟨n+m+1,_,?_,?_,final,?_⟩
  · have mono:=(evaluator p).cap.monotone (Nat.le_add_right a.length b.length)
    change n+m+1≤(evaluator p).cap.atN (a.length+b.length)+1
    dsimp [m];omega
  · rw [CoinsPoly.input_eq]
    exact h
  · change (List.replicate m true++[]).reverse=List.replicate m true
    simp

private def baseState (j : Fin 6) : Fin 12 := ⟨j.val,by omega⟩
private def digitState (j : Fin 6) : Fin 12 := ⟨6+j.val,by omega⟩
private def advance6 (j : Fin 6) : Fin 6 := ⟨(j.val+1)%6,by omega⟩
private def flag (j : Fin 6) : Option Bool := if j.val=5 then some true else none

def pass : Pass 11 where
  move q b:=if h:q.val<6 then
      let j:Fin 6:=⟨q.val,h⟩
      if b then (digitState j,none) else (baseState (advance6 j),flag j)
    else (baseState ⟨q.val-6,by have:=q.isLt;omega⟩,none)
  finish _:=none

private theorem one (v x : Word) (j : Fin 6) :
    scan pass (baseState j) (TMRegisterScan.record v++x)=
      prepend (flag j) (scan pass (baseState (advance6 j)) x) := by
  induction v with
  | nil=>simp [TMRegisterScan.record,scan,pass,baseState,j.isLt]
  | cons b bs ih=>
    change prepend _ (prepend _ (scan pass _ (TMRegisterScan.record bs++x)))=_
    simpa [pass,baseState,digitState,j.isLt,prepend] using ih

private theorem batches (vs : List Word) (j : Fin 6) :
    scan pass (baseState j) (TMRegisterScan.bank vs)=List.replicate ((j.val+vs.length)/6) true := by
  induction vs generalizing j with
  | nil=>simp [TMRegisterScan.bank,scan,pass,prepend,Nat.div_eq_of_lt j.isLt]
  | cons x xs ih=>
    change scan pass (baseState j) (TMRegisterScan.record x++TMRegisterScan.bank xs)=_
    rw [one,ih,List.length_cons]
    by_cases h:j.val=5
    · simp only [flag,h,ite_true,prepend,Option.elim_some,advance6]
      rw [show (5+(xs.length+1))/6=xs.length/6+1 by omega,List.replicate_succ]
      simp
    · have hj:=j.isLt
      simp only [flag,h,ite_false,prepend,Option.elim_none,advance6]
      congr 1
      omega

def budgetPoly : P := .plus (.plus (.times (.k 96643) (powP (.plus (.times (.k 2) .var) (.k 1)) 3))
    (.times (.k 3) .var)) (.k 1)
def machine := Compose.machine SyntaxFilter.machine
    (Compose.machine (GraphScan.machine pass) (lengthMachine budgetPoly))

theorem budget (w : Word) (cubic : SingleConstruction.Degree (ClassesEncoding.decode w).val.1) :
    (execute machine w []).val=List.replicate (Suitable.budget (ClassesEncoding.decode w).val.1) true := by
  let es:=(ClassesEncoding.decode w).val.1
  let ns:=GridSparseLabelBits.fields es
  have cube:=GridSparseLabels.input_degree es cubic
  have size:=PlaneEmbeddingHandshake.input_size (GridSparseLabels.encoded es) cube
  have edges:=(GridSparsePipeline.input_fits es).2.2
  rw [edges] at size
  have len : ∀ l : List Arc,(GridSparseLabelBits.fields l).length=2*l.length := by
    intro l;induction l with
    | nil=>rfl
    | cons a l ih=>simp [GridSparseLabelBits.fields] at ih ⊢;omega
  have counts : (ns.map Nat.bits).length=2*es.length := (List.length_map ..).trans (len es)
  rw [machine,Compose.exact_result,SyntaxFilter.endpoints,Compose.exact_result,unary_polynomial]
  change List.replicate (budgetPoly.atN (execute (GraphScan.machine pass) (Words.encode ns) []).val.length) true=_
  rw [←GraphSearch.bank_bits,GraphScan.execute_scan,show (0:Fin 12)=baseState 0 by rfl,batches,List.length_replicate,counts]
  have nv : 2*((0+2*es.length)/6)=(GridSparseLabels.names es).length := by omega
  have ne : 3*((0+2*es.length)/6)=es.length := by omega
  simp only [budgetPoly,P.atN,powP_at,Fin.val_zero,Suitable.budget]
  change List.replicate (96643*(2*((0+2*es.length)/6)+1)^3+3*((0+2*es.length)/6)+1) true=_
  rw [nv,ne,edges]

end MostLikelyDelaunay.PolynomialBudget

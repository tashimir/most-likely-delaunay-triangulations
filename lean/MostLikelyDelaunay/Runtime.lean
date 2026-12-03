-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.OneCallDecision
import MostLikelyDelaunay.ClassesMachine

namespace MostLikelyDelaunay.Runtime
open OneCallDecision ClassesEncoding RandomizedSolver Classes FairCoins PolynomialBounds
open SingleSchedule BitArithmeticWords FaceCost
open scoped DictPrimitives

theorem prep (F : Constants) (k : ℕ) : Bound size (fun x=>width (packet F k x).val+(packet F k x).cost) :=
  (RepeatedConstruction.polynomial F k).after Prod.fst ((input size).weaken (fun x=>by unfold size;omega))

theorem wire (F : Constants) (k : ℕ) : Bound size (fun x=>CompletionBudget.siteBits (packet F k x).val.1) := by
  apply ((const size 8).mul (prep F k)).weaken
  intro x
  have h:=CompletionBudget.output_length (packet F k x).val.1
  change _≤8*(width (packet F k x).val.1+width (packet F k x).val.2+1+_)
  omega

theorem coins_bound (F : Constants) (k : ℕ) (s : Solver) : Bound size (bitCount F k s) :=
  (wire F k).applyP s.clock

theorem setup_time (F : Constants) (k : ℕ) (s : Solver) : Bound size (fun x=>(setup F k s x).cost) := by
  have w:=wire F k
  have clock:=(w.add (const size 1)).applyP (clockBudget s.clock)
  have writing:=(const size 16).mul (w.applyP (powP .var 3))
  apply (((((prep F k).add writing).add w).add clock).add (const size 1)).weaken
  intro x
  have h:=clock_polynomial s.clock (CompletionBudget.siteBits (packet F k x).val.1)
  have hwrite:=QueryWire.write_bound (packet F k x).val.1
  simp only [setup,QueryWire.write_val,CompletionBudget.tape_length,P.atN,powP_at]
  omega

theorem run_time (F : Constants) (k : ℕ) (s : Solver) (fast : Fast s) :
    ∃ C d : ℕ,∀ x (t:Tape (bitCount F k s x)),
      (run F k s x (List.ofFn t)).cost≤C*(size x+1)^d := by
  let Y:=Σ x:Input,Tape (bitCount F k s x)
  let m (z:Y):=size z.1
  let p (z:Y):=packet F k z.1
  let a (z:Y):=output s (p z).val.1 z.2
  let request (z:Y):Request:=(z.1.1.raw,z.1.2,(p z).val.2,(a z).val)
  have inp : Bound m (fun z:Y=>size z.1):=input m
  have pre:=(prep F k).after Sigma.fst inp
  have w:=(wire F k).after Sigma.fst inp
  have rnd:=(coins_bound F k s).after Sigma.fst inp
  obtain ⟨v,j,h⟩:=fast
  have out : Bound m (fun z=>width (a z).val+(a z).cost) := by
    apply ((const m v).mul ((w.add (const m 1)).applyP (powP .var j))).weaken
    exact fun z=>by simpa only [P.atN,powP_at] using h (p z).val.1 z.2
  have req : Bound m (fun z=>replySize (request z)) := by
    apply ((inp.add pre).add out).weaken
    intro z
    change GridSparseLabelBits.inputBits z.1.1.raw+z.1.2.bits.length+width (p z).val.2+width (a z).val+1≤
      (GridSparseLabelBits.inputBits z.1.1.raw+z.1.2.bits.length+1+
      (width (p z).val.1+width (p z).val.2+1+(p z).cost))+(width (a z).val+(a z).cost)
    omega
  have test:=reply_time.after request req
  have total:=(((((pre.add w).add rnd).add out).add test).add (const m 2)).power
  obtain ⟨C,d,b⟩:=total
  refine ⟨C,d,fun x t=>?_⟩
  let z:Y:=⟨x,t⟩
  have total:=b z
  change width (p z).val+(p z).cost+CompletionBudget.siteBits (p z).val.1+
    bitCount F k s x+(width (a z).val+(a z).cost)+
    (decideReply x.1.raw x.2 (p z).val.2 (a z).val).cost+2≤_ at total
  change (p z).cost+CompletionBudget.siteBits (p z).val.1+(List.ofFn t).length+(a z).cost+
    (decideReply x.1.raw x.2 (p z).val.2 (a z).val).cost+2≤_
  rw [List.length_ofFn]
  change _≤C*(size x+1)^d at total
  omega

def kernel (F : Constants) (k : ℕ) (s : Solver) (fast : Fast s) : Kernel Input size where
  bits:=bitCount F k s
  setup:=OneCallDecision.setup F k s
  setup_exact:=OneCallDecision.setup_exact F k s
  setupBound:=setup_time F k s
  coinBound:=coins_bound F k s
  run:=fun x t=>OneCallDecision.run F k s x (List.ofFn t)
  timeBound:=run_time F k s fast

end MostLikelyDelaunay.Runtime

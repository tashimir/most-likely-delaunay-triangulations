-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ClassesMachine
import MostLikelyDelaunay.WordMachine
import MostLikelyDelaunay.RandomizedSolver

namespace MostLikelyDelaunay.WordKernel
open PolynomialBounds Classes FaceCost BitArithmeticWords FairCoins

structure WordCode where
  machine : WordMachine.Machine
  clock : P

open scoped ParamArithmetic in
private def readBits (i : WordCode) (w : Word) : Meter ℕ :=
  let p:=RandomizedSolver.readClock i.clock
  ⟨p.val w.length,2*w.length+p.cost w.length+2⟩

private theorem read_exact (i : WordCode) (w : Word) :
    (readBits i w).val=i.clock.atN w.length := RandomizedSolver.readClock_value i.clock w.length

open scoped ParamArithmetic in
private theorem setup_bound (i : WordCode) : Bound List.length (fun w=>(readBits i w).cost) := by
  let p:=(RandomizedSolver.readClock i.clock).cap
  let B := ((input (@List.length Bool)).add (const _ 1)).applyP p
  apply ((((const _ 2).mul (input _)).add B).add (const _ 2)).weaken
  intro w
  have h:=RandomizedSolver.readClock_bound i.clock w.length
  change 2*w.length+(RandomizedSolver.readClock i.clock).cost w.length+2≤2*w.length+p.atN (w.length+1)+2
  dsimp only [p]
  omega

def wordMap (p : WordMachine.Machine) : Transform Word List.length Word List.length where
  run w:=WordMachine.execute p w []
  bound := by
    obtain ⟨C,d,h⟩:=WordMachine.cost p
    exact of_power ⟨C,d,fun w=>by simpa only [List.length_nil,Nat.add_zero] using h w []⟩

def wordKernel (i : WordCode) : Kernel Word List.length where
  bits w:=i.clock.atN w.length
  setup := readBits i
  setup_exact := read_exact i
  setupBound := setup_bound i
  coinBound := ⟨i.clock,fun _=>le_rfl⟩
  run w r:=
    let word:=List.ofFn r
    let result:=WordMachine.execute i.machine w word
    ⟨result.val.headD false, word.length*3+result.cost+2⟩
  timeBound := by
    obtain ⟨C,d,h⟩:=WordMachine.cost i.machine
    let n:=@List.length Bool
    let tape:= (input n).applyP i.clock
    let base:=((input n).add tape).add (const n 1)
    let elapsed:=(const n C).mul (base.applyP (powP .var d))
    obtain ⟨K,j,cap⟩:=(((tape.mul (const n 3)).add elapsed).add (const n 2)).power
    refine ⟨K,j,fun w r=>?_⟩
    let word:=List.ofFn r
    have work:=h w word
    have wide:word.length=i.clock.atN w.length:=List.length_ofFn
    rw [wide] at work
    have major:=cap w
    simp only [P.atN,powP_at,n] at major
    change word.length*3+(WordMachine.execute i.machine w word).cost+2≤_
    rw [wide]
    omega

end MostLikelyDelaunay.WordKernel

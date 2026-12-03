-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.QueryWire
import MostLikelyDelaunay.FaceWire
import MostLikelyDelaunay.WordMachine
import MostLikelyDelaunay.RandomizedSolver

namespace MostLikelyDelaunay.Coded
open FaceCost FairCoins DecoderBits BitArithmeticWords
open scoped DictPrimitives

structure Algorithm where
  machine : WordMachine.Machine
  randClock : P

def run (p : Algorithm) (xs : List GridCurves.Point) (r : List Bool) : Meter (Option (List Face)) :=
  let x:=QueryWire.write xs
  let response:=WordMachine.execute p.machine x.val r
  let fs:=FaceWire.decode response.val
  ⟨fs.val,x.cost+response.cost+fs.cost+2⟩

def solver (p : Algorithm) : RandomizedSolver.Solver := ⟨p.randClock,run p⟩

theorem output_val (p : Algorithm) (xs : List GridCurves.Point) (r : List Bool) :
    ((solver p).execute xs r).val =
      (FaceWire.decode (WordMachine.execute p.machine (CompletionBudget.tape xs) r).val).val := by
  simp only [solver,run,QueryWire.write_val]

theorem fast (p : Algorithm) : RandomizedSolver.Fast (solver p) := by
  obtain ⟨C,d,machine⟩:=WordMachine.cost p.machine
  obtain ⟨F,read⟩:=FaceWire.decode_bound
  let input := P.plus (.plus .var p.randClock) (.k 1)
  let M := P.times (.k C) (powP input d)
  let Q := P.times (.k 16) (powP .var 3)
  let total := P.plus (.plus Q M) (.plus (.comp F M) (.k 2))
  obtain ⟨a,j,h⟩:=total.power
  refine ⟨a,j,?_⟩
  intro xs t
  let n:=CompletionBudget.siteBits xs
  let r:=List.ofFn t
  let x:=QueryWire.write xs
  let y:=WordMachine.execute p.machine x.val r
  have xl : x.val.length=n := by rw [QueryWire.write_val,CompletionBudget.tape_length]
  have rl : r.length=p.randClock.atN n := by exact List.length_ofFn
  have mc : y.val.length+y.cost≤M.atN n := by
    have e:=machine x.val r
    rw [xl,rl] at e
    simpa only [M,input,P.atN,powP_at] using e
  have qc : x.cost≤Q.atN n := by
    simpa only [Q,P.atN,powP_at] using QueryWire.write_bound xs
  have read_time := (read y.val).trans (F.monotone ((Nat.le_add_right ..).trans mc))
  change width (FaceWire.decode y.val).val+(FaceWire.decode y.val).cost ≤ F.atN (M.atN n) at read_time
  apply le_trans _ (h n)
  change width (FaceWire.decode y.val).val+
    (x.cost+y.cost+(FaceWire.decode y.val).cost+2) ≤
      Q.atN n+M.atN n+(F.atN (M.atN n)+2)
  omega

end MostLikelyDelaunay.Coded

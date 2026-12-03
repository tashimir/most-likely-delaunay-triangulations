-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.RandomizedSolver
import MostLikelyDelaunay.ClassesPairs
import MostLikelyDelaunay.Verify
import MostLikelyDelaunay.MachineTime
import MostLikelyDelaunay.QueryWire

namespace MostLikelyDelaunay.OneCallDecision
open PolynomialBounds ClassesEncoding RandomizedSolver BitArithmeticWords FaceCost
open DecoderBits DecoderProgram SingleSchedule GridEdgeListProducer
open scoped DictPrimitives

def yes (x : Input) := Verify.Yes x.1.raw x.2

def decideReply (raw : List Arc) (k : ℕ) (bs : List Block) : Option (List Face) → Meter Bool
  | none=>⟨false,1⟩
  | some fs=>
    let d:=OraclePrograms.resume raw bs fs
    let a:=Verify.check raw k d.val
    ⟨a.val,d.cost+a.cost+2⟩

theorem accepted (raw : List Arc) (k : ℕ) (bs : List Block) (o : Option (List Face)) :
    (decideReply raw k bs o).val=true → Verify.Yes raw k := by
  cases o with
  | none=>intro h;contradiction
  | some fs=>exact Verify.sound raw k _

abbrev Request := List Arc × ℕ × List Block × Option (List Face)
def replySize (q : Request) := GridSparseLabelBits.inputBits q.1+q.2.1.bits.length+width q.2.2.1+width q.2.2.2+1

theorem reply_time : Bound replySize (fun q=>(decideReply q.1 q.2.1 q.2.2.1 q.2.2.2).cost) := by
  obtain ⟨a,j,dec⟩:=MachineTime.polynomial
  let u:=(const replySize a).mul ((input replySize).applyP (powP .var j))
  let room:=((input replySize).add u).add (const replySize 2)
  let test:=(const replySize 100).mul (room.applyP (powP .var 4))
  apply ((u.add test).add (const replySize 2)).weaken
  rintro ⟨raw,k,bs,o⟩
  cases o with
  | none=>change 1≤_+2;omega
  | some fs=>
    let q:Request:=(raw,k,bs,some fs)
    let res:=OraclePrograms.resume raw bs fs
    have len : width fs+GridSparseLabelBits.inputBits raw+width bs+1≤replySize q := by
      change _≤GridSparseLabelBits.inputBits raw+k.bits.length+width bs+(width fs+1)+1
      omega
    have d : width res.val+res.cost≤a*(replySize q)^j :=
      (dec fs raw bs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len _))
    have roomFit : GridSparseLabelBits.inputBits raw+width res.val+k.bits.length+2≤
        replySize q+a*(replySize q)^j+2 := by
      have : GridSparseLabelBits.inputBits raw+k.bits.length≤replySize q := by
        change _≤GridSparseLabelBits.inputBits raw+k.bits.length+width bs+(width fs+1)+1
        omega
      omega
    have v:=(Verify.cost raw k res.val).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left roomFit 4))
    change res.cost+(Verify.check raw k res.val).cost+2≤_
    simp only [P.atN,powP_at]
    change _≤a*(replySize q)^j+100*(replySize q+a*(replySize q)^j+2)^4+2
    omega

def packet (F : Constants) (k : ℕ) (x : Input) := RepeatedConstruction.prepare F k x.1.raw

def bitCount (F : Constants) (k : ℕ) (s : Solver) (x : Input) := coins s (packet F k x).val.1

def setup (F : Constants) (k : ℕ) (s : Solver) (x : Input) : Meter ℕ :=
  let p:=packet F k x
  let w:=QueryWire.write p.val.1
  let n:=w.val.length
  ⟨clockEval s.clock n,p.cost+w.cost+n+clockTime s.clock n+1⟩

theorem setup_exact (F : Constants) (k : ℕ) (s : Solver) (x : Input) :
    (setup F k s x).val=bitCount F k s x := by
  simp only [setup,QueryWire.write_val,CompletionBudget.tape_length,clock_correct]
  rfl

def run (F : Constants) (k : ℕ) (s : Solver) (x : Input) (random : List Bool) : Meter Bool :=
  let p:=packet F k x
  let o:=s.execute p.val.1 random
  let z:=decideReply x.1.raw x.2 p.val.2 o.val
  ⟨z.val,p.cost+CompletionBudget.siteBits p.val.1+random.length+o.cost+z.cost+2⟩

theorem never (F : Constants) (k : ℕ) (s : Solver) (x : Input) (h : ¬yes x) (r : List Bool) :
    (run F k s x r).val=false := by
  cases e : (run F k s x r).val with
  | false=>rfl
  | true=>exact False.elim (h (accepted x.1.raw x.2 _ _ e))

end MostLikelyDelaunay.OneCallDecision

-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.Preprocessing
import MostLikelyDelaunay.DictTape

namespace MostLikelyDelaunay.OraclePrograms
open SingleSchedule DecoderBits BitArithmeticWords GridEdgeListProducer FaceCost
open scoped DictPrimitives

abbrev Oracle := List GridCurves.Point → List Face

inductive Program : ℕ → Type
  | done (result : Meter (List ℕ)) : Program 0
  | ask (cost : ℕ) (centres : List GridCurves.Point) (next : List Face → Program n) : Program (n+1)

def evaluate (oracle : Oracle) : {n : ℕ} → Program n → Meter (List ℕ)
  | _,.done r=>r
  | _,.ask before centres next=>
    let r:=evaluate oracle (next (oracle centres))
    ⟨r.val,before+1+r.cost⟩

def calls (oracle : Oracle) : {n : ℕ} → Program n → ℕ
  | _,.done _=>0
  | _,.ask _ centres next=>calls oracle (next (oracle centres))+1

theorem calls_eq (oracle : Oracle) (p : Program n) : calls oracle p=n := by
  induction p with
  | done r=>rfl
  | ask _ _ _ ih=>exact congrArg (·+1) (ih _)

def resume (raw : List Arc) (bs : List DecoderProgram.Block) (fs : List Face) : Meter (List ℕ) :=
  let w:=DictTape.run fs raw bs
  let d:=DecoderProgram.run w.val fs raw bs
  ⟨d.val,w.cost+d.cost+width d.val+1⟩

def reduction (F : Constants) (raw : List Arc) : Program 1 :=
  let r:=Preprocessing.prepare F raw
  .ask (r.cost+CompletionBudget.siteBits r.val.1) r.val.1 (fun fs=>.done (resume raw r.val.2 fs))

theorem single (F : Constants) (raw : List Arc) (oracle : Oracle) : calls oracle (reduction F raw)=1 :=
  calls_eq oracle _

end MostLikelyDelaunay.OraclePrograms

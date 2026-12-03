-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.CheckerLongest
import MostLikelyDelaunay.CheckerWitness
import MostLikelyDelaunay.ExtractBlocks
import MostLikelyDelaunay.OneCallDecision

namespace MostLikelyDelaunay.Checker
open LayoutCode BinaryOps ExtractTypes
set_option maxRecDepth 4096

abbrev Input := ((List Face × List Edge) × List Block) × N

def selection : Op ((List Face × List Edge) × List Block) (List N) :=
  ExtractBlocks.candidates.comp CheckerLongest.best

theorem selected (fs : List Face) (es : List Edge) (bs : List Block) :
    (selection.val ((fs,es),bs)).map N.n=(OraclePrograms.resume (es.map evalEdge) (bs.map bval) (fs.map fval)).val := by
  change (CheckerLongest.best.val (ExtractBlocks.candidates.val ((fs,es),bs))).map N.n=_
  rw [CheckerLongest.first_maximum,ExtractBlocks.candidates_val]
  change _=(DecoderProgram.run (DictTape.run (fs.map fval) (es.map evalEdge) (bs.map bval)).val (fs.map fval) (es.map evalEdge) (bs.map bval)).val
  rw [DictTape.evaluated]
  exact (DecoderTape.polynomial (fs.map fval) (es.map evalEdge) (bs.map bval)).1.symm

def check : Op Input Bool :=
  ((fst.L.R.pair (fst.comp selection)).pair snd).comp CheckerWitness.verify

theorem correct (fs : List Face) (es : List Edge) (bs : List Block) (k : N) :
    check.val (((fs,es),bs),k) =
      (OneCallDecision.decideReply (es.map evalEdge) k.n (bs.map bval) (some (fs.map fval))).val := by
  change CheckerWitness.verify.val ((es,selection.val ((fs,es),bs)),k)=_
  rw [CheckerWitness.verify_value,selected]
  rfl

end MostLikelyDelaunay.Checker

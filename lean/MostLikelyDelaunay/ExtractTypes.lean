-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.BinaryOps
import MostLikelyDelaunay.DecoderCost

namespace MostLikelyDelaunay.ExtractTypes
open BinaryOps

abbrev Q := (N × N) × (N × N)
abbrev Row := N × (Q × List Q)
abbrev Block := List Row × List Q
abbrev Face := N × N × N
abbrev Edge := N × N

def qval (q : Q) : DecoderProgram.Quartet := ![q.1.1.n,q.1.2.n,q.2.1.n,q.2.2.n]
def rval (r : Row) : DecoderProgram.Row := ⟨r.1.n,qval r.2.1,r.2.2.map qval⟩
def bval (b : Block) : DecoderProgram.Block := ⟨b.1.map rval,b.2.map qval⟩
def fval (f : Face) : DecoderBits.Face := (f.1.n,f.2.1.n,f.2.2.n)
def evalEdge (e : Edge) : ℕ×ℕ := (e.1.n,e.2.n)

end MostLikelyDelaunay.ExtractTypes

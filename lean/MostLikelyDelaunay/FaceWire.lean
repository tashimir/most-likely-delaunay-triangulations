-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FaceRecords
import MostLikelyDelaunay.Words
import MostLikelyDelaunay.PolynomialBounds

namespace MostLikelyDelaunay.FaceWire
open DecoderBits FaceCost BitArithmeticWords PolynomialBounds
open scoped DictPrimitives

def unpack : Option (List ℕ) → Meter (Option (List Face))
  | none => ⟨none,1⟩
  | some ns => triples ns

theorem unpack_bound (ns : Option (List ℕ)) : width (unpack ns).val+(unpack ns).cost≤4*width ns := by
  cases ns with
  | none => decide
  | some ns =>
    have h:=triples_bound ns
    change width (triples ns).val+(triples ns).cost ≤ 4*(width ns+1)
    omega

def encode (fs : List Face) := Words.encode (fields fs)

theorem encode_length (fs : List Face) : (encode fs).length≤2*width fs := by
  simpa only [encode,fields_width] using Words.encode_length_le (fields fs)

def write (fs : List Face) : Meter (List Bool) := ⟨encode fs,8*(width fs+1)^2⟩

theorem write_bound (fs : List Face) : (write fs).val.length+(write fs).cost≤10*(width fs+1)^2 := by
  have h:=encode_length fs
  change (encode fs).length+8*(width fs+1)^2≤_
  nlinarith

def decode (word : List Bool) : Meter (Option (List Face)) :=
  let ns:=Words.read word
  let fs:=unpack ns.val
  ⟨fs.val,ns.cost+fs.cost+1⟩

theorem round_trip (fs : List Face) : (decode (encode fs)).val=some fs := by
  simp only [decode,encode,Words.read_encode,unpack,triples_fields]

theorem decode_bound : Bound List.length (fun w:List Bool=>width (decode w).val+(decode w).cost) := by
  obtain ⟨C,d,h⟩:=Words.read_bound
  have r : Bound List.length (fun w:List Bool=>width (Words.read w).val+(Words.read w).cost) :=
    of_power ⟨C,d,h⟩
  apply (((const _ 4).mul r).add (r.add (const _ 1))).weaken
  intro word
  have := unpack_bound (Words.read word).val
  dsimp only [decode]
  omega

end MostLikelyDelaunay.FaceWire

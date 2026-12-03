-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ClassesPairs
import MostLikelyDelaunay.DecoderBits

namespace MostLikelyDelaunay.FaceWire
open DecoderBits FaceCost BitArithmeticWords
open scoped DictPrimitives

def fields : List Face → List ℕ
  | [] => []
  | (a,b,c)::fs => a::b::c::fields fs

theorem fields_width (fs : List Face) : width (fields fs) = width fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨a,b,c⟩
    change a.bits.length+1+(b.bits.length+1+(c.bits.length+1+width (fields fs))) =
      a.bits.length+(b.bits.length+c.bits.length+1)+1+1+width fs
    omega

def triples : List ℕ → Meter (Option (List Face))
  | [] => ⟨some [],1⟩
  | [_] | [_,_] => ⟨none,3⟩
  | a::b::c::ns =>
    let z:=triples ns
    ⟨z.val.map (fun fs=>(a,b,c)::fs),z.cost+a.bits.length+b.bits.length+c.bits.length+8⟩

theorem triples_fields (fs : List Face) : (triples (fields fs)).val=some fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨a,b,c⟩
    change Option.map (fun tail=>(a,b,c)::tail) (triples (fields fs)).val=_
    rw [ih]
    rfl

theorem triples_bound (ns : List ℕ) : width (triples ns).val+(triples ns).cost ≤ 4*width ns := by
  induction ns using triples.induct with
  | case1 => decide
  | case2 a => change 1+3≤4*(a.bits.length+1+1); omega
  | case3 a b => change 1+3≤4*(a.bits.length+1+(b.bits.length+1+1)); omega
  | case4 a b c ns ih =>
    let z := triples ns
    change width z.val+z.cost ≤ 4*width ns at ih
    change width (z.val.map (fun fs=>(a,b,c)::fs))+(z.cost+a.bits.length+b.bits.length+c.bits.length+8) ≤
      4*(a.bits.length+1+(b.bits.length+1+(c.bits.length+1+width ns)))
    cases h : z.val with
    | none =>
      rw [h] at ih
      change 1+z.cost ≤ _ at ih
      change 1+(z.cost+a.bits.length+b.bits.length+c.bits.length+8) ≤ _
      omega
    | some fs =>
      rw [h] at ih
      change width fs+1+z.cost ≤ _ at ih
      change a.bits.length+(b.bits.length+c.bits.length+1)+1+1+width fs+1+
        (z.cost+a.bits.length+b.bits.length+c.bits.length+8) ≤ _
      omega

end MostLikelyDelaunay.FaceWire

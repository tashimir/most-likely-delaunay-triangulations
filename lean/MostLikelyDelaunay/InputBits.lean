-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Sites
import MostLikelyDelaunay.SamplerLoop

namespace MostLikelyDelaunay.InputBits
open LayoutCode Sites SamplerLoop

def rationalBits (x : ℚ) := x.num.natAbs.size+x.den.size+2
def pointBits (p : Point) := rationalBits p.1+rationalBits p.2+1
def siteBits (p : Site) := pointBits p.1+pointBits p.2.1+pointBits p.2.2+2

def binaryLength (x : Data) :=
  (x.1.map siteBits).sum+x.1.length+rationalBits x.2.1+rationalBits x.2.2+2

theorem rational_length (x : ℚ) : (enc x).length≤4*rationalBits x := by
  have h:=(rat_sizes x).2.2
  unfold rationalBits
  omega

private theorem point_length (p : Point) : (enc p).length≤8*pointBits p := by
  rcases p with ⟨x,y⟩
  rw [len_pair]
  change _≤8*(rationalBits x+rationalBits y+1)
  have a:=rational_length x
  have b:=rational_length y
  omega

private theorem site_length (p : Site) : (enc p).length≤16*siteBits p := by
  rcases p with ⟨a,b,c⟩
  rw [len_pair a (b,c),len_pair b c]
  change _≤16*(pointBits a+pointBits b+pointBits c+2)
  have ha:=point_length a
  have hb:=point_length b
  have hc:=point_length c
  omega

private theorem list_length (xs : List Site) :
    (enc xs).length≤32*((xs.map siteBits).sum+xs.length) := by
  induction xs with
  | nil=>decide
  | cons x xs ih=>
    have h:=site_length x
    change (TMRegisterScan.record (enc x)++enc xs).length≤_
    simp only [List.length_append,Bootstrap.record_size,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem encoded_le (x : Data) : (enc x).length≤64*binaryLength x := by
  rcases x with ⟨xs,ε,δ⟩
  rw [len_pair,len_pair]
  change _≤64*((xs.map siteBits).sum+xs.length+rationalBits ε+rationalBits δ+2)
  have hl:=list_length xs
  have he:=rational_length ε
  have hd:=rational_length δ
  omega

theorem sites_le (x : Data) : x.1.length≤binaryLength x := by unfold binaryLength;omega

end MostLikelyDelaunay.InputBits

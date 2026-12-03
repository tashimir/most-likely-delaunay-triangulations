-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.DictPrimitives

namespace MostLikelyDelaunay.Words
open FaceCost BitArithmeticWords
open scoped DictPrimitives

private def digits (bs : List Bool) := bs.flatMap (fun b=>[true,b])

def encode : List ℕ → List Bool
  | []=>[]
  | n::ns=>digits n.bits ++ false::encode ns

private def extend (b : Bool) : Option (List ℕ) → Option (List ℕ)
  | some (n::xs)=>some (Nat.bit b n::xs)
  | _=>none

def parse : List Bool → Option (List ℕ)
  | []=>some []
  | false::xs=>(parse xs).map (0::·)
  | [true]=>none
  | true::b::xs=>extend b (parse xs)

private theorem parse_digits (bs tail : List Bool) (vs : List ℕ) (h : parse tail=some vs) :
    parse (digits bs ++ false::tail)=some (bs.foldr Nat.bit 0::vs) := by
  induction bs with
  | nil=>simp [digits,parse,h]
  | cons b bs ih=>
    change extend b (parse (digits bs ++ false::tail))=_
    rw [ih];rfl

private theorem bits_value (n : ℕ) : n.bits.foldr Nat.bit 0=n := by
  induction n using Nat.binaryRec' with
  | zero=>rfl
  | bit b n pos ih=>simp [Nat.bits_append_bit n b pos,ih]

private theorem bit_length (b : Bool) (n : ℕ) : (Nat.bit b n).bits.length≤n.bits.length+1 := by
  by_cases h : n=0
  · subst n;cases b <;> decide
  · rw [Nat.bits_append_bit n b (by simp [h]),List.length_cons]

private theorem parsed_width (w : List Bool) : width (parse w)≤w.length+2 := by
  induction w using parse.induct with
  | case1=>decide
  | case2 xs ih=>
    cases h:parse xs with
    | none=>simp only [h] at ih;simp [parse,h];change 1≤_;omega
    | some vs=>
      change width (Option.map _ (parse xs))≤_
      rw [h];rw [h] at ih;change width vs+1≤_ at ih;change (0+1+width vs)+1≤xs.length+1+2
      omega
  | case3=>decide
  | case4 b xs ih=>
    cases h:parse xs with
    | none=>change width (extend b (parse xs))≤_;rw [h];change 1≤_;omega
    | some vs=>
      cases vs with
      | nil=>change width (extend b (parse xs))≤_;rw [h];change 1≤_;omega
      | cons n vs=>
        change width (extend b (parse xs))≤_;rw [h]
        simp only [h] at ih
        change (n.bits.length+1+width vs)+1≤_ at ih
        change ((Nat.bit b n).bits.length+1+width vs)+1≤xs.length+1+1+2
        have :=bit_length b n;omega

def read : List Bool → Meter (Option (List ℕ))
  | []=>⟨some [],1⟩
  | false::xs=>
    let r:=read xs
    ⟨r.val.map (0::·),r.cost+3⟩
  | [true]=>⟨none,1⟩
  | true::b::xs=>
    let r:=read xs
    ⟨extend b r.val,r.cost+2*xs.length+5⟩

theorem read_value (w : List Bool) : (read w).val=parse w := by
  induction w using parse.induct with
  | case1=>rfl
  | case2 xs ih=>simp only [read,parse,ih]
  | case3=>rfl
  | case4 b xs ih=>simp only [read,parse,ih]

theorem read_time (w : List Bool) : (read w).cost≤4*(w.length+1)^2 := by
  induction w using parse.induct with
  | case1=>decide
  | case2 xs ih=>
    change (read xs).cost+3≤4*(xs.length+1+1)^2
    nlinarith only [ih,Nat.zero_le xs.length]
  | case3=>decide
  | case4 b xs ih=>
    change (read xs).cost+2*xs.length+5≤4*(xs.length+1+1+1)^2
    nlinarith only [ih,Nat.zero_le xs.length]

theorem read_encode (vs : List ℕ) : (read (encode vs)).val=some vs := by
  rw [read_value]
  induction vs with
  | nil=>rfl
  | cons n ns ih=>simpa only [encode,bits_value] using parse_digits n.bits (encode ns) ns ih

theorem read_bound : ∃ C d : ℕ,∀ w : List Bool, width (read w).val+(read w).cost≤C*(w.length+1)^d := by
  refine ⟨6,2,?_⟩
  intro w
  have h:=parsed_width w
  have t:=read_time w
  rw [read_value]
  nlinarith

private theorem digits_length (bs : List Bool) : (digits bs).length=2*bs.length := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>change (digits bs).length+1+1=_;rw [ih,List.length_cons];omega

theorem encode_length_le (vs : List ℕ) : (encode vs).length≤2*width vs := by
  induction vs with
  | nil=>decide
  | cons n ns ih=>
    simp only [encode,List.length_append,List.length_cons,digits_length]
    change _≤2*(n.bits.length+1+width ns)
    omega

end MostLikelyDelaunay.Words

-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GraphShape

namespace MostLikelyDelaunay.ClassesEncoding
open GridEdgeListProducer GridSparseLabelBits BitArithmeticWords FaceCost
open scoped DictPrimitives

abbrev Input := GraphShape.Graph × ℕ
def size (x : Input) := GraphShape.bits x.1+x.2.bits.length+1
def dataSize (x : List Arc × ℕ) := inputBits x.1+x.2.bits.length+1

def pairs : List ℕ→Meter (Option (List Arc))
  | []=>⟨some [],1⟩
  | [_]=>⟨none,2⟩
  | a::b::xs=>
    let z:=pairs xs
    ⟨z.val.map (fun raw=>(a,b)::raw),z.cost+a.bits.length+b.bits.length+6⟩

private theorem bits_cons (a b : ℕ) (raw : List Arc) :
    inputBits ((a,b)::raw)=inputBits raw+a.bits.length+b.bits.length+2 := by
  simp [inputBits,volume,fields,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  omega

private theorem pairs_bound (xs : List ℕ) :
    ((pairs xs).val.elim 1 inputBits)+(pairs xs).cost≤4*width xs := by
  induction xs using pairs.induct with
  | case1 => decide
  | case2 a => change 1+2≤4*(a.bits.length+1+1); omega
  | case3 a b xs ih =>
    cases h : (pairs xs).val with
    | none =>
      simp only [h,Option.elim] at ih
      change (Option.map _ (pairs xs).val).elim 1 inputBits+((pairs xs).cost+a.bits.length+b.bits.length+6)≤
        4*(a.bits.length+1+(b.bits.length+1+width xs))
      rw [h];simp only [Option.map_none,Option.elim]
      omega
    | some raw =>
      simp only [h,Option.elim] at ih
      change (Option.map _ (pairs xs).val).elim 1 inputBits+((pairs xs).cost+a.bits.length+b.bits.length+6)≤
        4*(a.bits.length+1+(b.bits.length+1+width xs))
      rw [h];simp only [Option.map_some,Option.elim,bits_cons]
      omega

theorem pairs_fields (raw : List Arc) : (pairs (fields raw)).val=some raw := by
  induction raw with
  | nil=>rfl
  | cons e es ih =>
    change Option.map (fun tail=>e::tail) (pairs (fields es)).val=_
    rw [ih];rfl

def unpack (x : Option (List ℕ)) : Meter (List Arc × ℕ) :=
  match x with
  | none | some []=>⟨([],1),2⟩
  | some (k::ns)=>
    let r:=pairs ns
    let result:=match r.val with | none=>([],1) | some es=>(es,k)
    ⟨result,r.cost+k.bits.length+3⟩

theorem unpack_bound (x : Option (List ℕ)) :
    dataSize (unpack x).val+(unpack x).cost≤8*(width x+1) := by
  cases x with
  | none=>decide
  | some ns =>
    cases ns with
    | nil=>decide
    | cons k ns =>
      have h:=pairs_bound ns
      cases e : (pairs ns).val with
      | none =>
        simp only [e,Option.elim] at h
        simp only [unpack,e]
        change 3+((pairs ns).cost+k.bits.length+3)≤8*(k.bits.length+1+width ns+1+1)
        omega
      | some es =>
        simp only [e,Option.elim] at h
        simp only [unpack,e]
        change (inputBits es+k.bits.length+1)+((pairs ns).cost+k.bits.length+3)≤8*(k.bits.length+1+width ns+1+1)
        omega

theorem unpack_fields (raw : List Arc) (k : ℕ) :
    (unpack (some (k::fields raw))).val=(raw,k) := by simp [unpack,pairs_fields]

end MostLikelyDelaunay.ClassesEncoding

-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Classes
import MostLikelyDelaunay.ClassesPairs
import MostLikelyDelaunay.Words

namespace MostLikelyDelaunay.ClassesEncoding
open Classes GridEdgeListProducer GridSparseLabelBits SingleConstruction BitArithmeticWords PolynomialBounds FaceCost
open scoped DictPrimitives

def decode (w : Word) : Meter (List Arc × ℕ) :=
  let a:=Words.read w
  let b:=unpack a.val
  ⟨b.val,a.cost+b.cost+1⟩

def encode (raw : List Arc) (k : ℕ) := Words.encode (k::fields raw)

theorem round_trip (raw : List Arc) (k : ℕ) : (decode (encode raw k)).val=(raw,k) := by
  simp only [decode,encode,Words.read_encode,unpack_fields]

theorem decode_bound : Bound List.length (fun w:Word=>dataSize (decode w).val+(decode w).cost) := by
  obtain ⟨C,d,checked⟩:=Words.read_bound
  have h : Bound List.length (fun w:Word=>width (Words.read w).val+(Words.read w).cost) :=
    of_power ⟨C,d,checked⟩
  apply ((((const _ 8).mul (h.add (const _ 1))).add h).add (const _ 1)).weaken
  intro w
  have := unpack_bound (Words.read w).val
  dsimp only [decode]
  omega

private theorem volume_width (ns : List ℕ) : width ns = volume ns+1 := by
  induction ns with
  | nil=>rfl
  | cons a as ih=>
    change a.bits.length+1+width as=(a.bits.length+1+volume as)+1
    rw [ih];omega

private theorem input_width (raw : List Arc) (k : ℕ) :
    width (k::fields raw)=dataSize (raw,k) := by
  change k.bits.length+1+width (fields raw)=volume (fields raw)+1+k.bits.length+1
  rw [volume_width];omega

theorem encode_length (raw : List Arc) (k : ℕ) :
    (encode raw k).length≤2*dataSize (raw,k) :=
  (Words.encode_length_le _).trans_eq (congrArg (2*·) (input_width raw k))

private def writeFields : List ℕ → Meter Word
  | []=>⟨[],1⟩
  | a::as=>
    let r:=writeFields as
    let word:=Words.encode [a]
    ⟨word++r.val,r.cost+8*(word.length+a.bits.length+1)⟩

private theorem writeFields_exact (ns : List ℕ) : (writeFields ns).val=Words.encode ns := by
  induction ns with
  | nil=>rfl
  | cons a ns ih=>simp [writeFields,Words.encode,ih,List.append_assoc]

private theorem writeFields_cost (ns : List ℕ) : (writeFields ns).cost≤48*width ns := by
  induction ns with
  | nil=>decide
  | cons a ns ih=>
    have p:=Words.encode_length_le [a]
    change _≤2*(a.bits.length+1+1) at p
    change (writeFields ns).cost+8*((Words.encode [a]).length+a.bits.length+1)≤48*(a.bits.length+1+width ns)
    omega

def write (raw : List Arc) (k : ℕ) : Meter Word :=
  let fields:=k::GridSparseLabelBits.fields raw
  let r:=writeFields fields
  ⟨r.val,r.cost+3*dataSize (raw,k)+2⟩

theorem write_exact (raw : List Arc) (k : ℕ) : (write raw k).val=encode raw k :=
  writeFields_exact _

theorem write_bound (raw : List Arc) (k : ℕ) :
    (write raw k).val.length+(write raw k).cost≤53*dataSize (raw,k)+2 := by
  rw [write_exact]
  have a:=encode_length raw k
  have b:=writeFields_cost (k::fields raw)
  rw [input_width] at b
  change _+((writeFields (k::fields raw)).cost+3*dataSize (raw,k)+2)≤_
  omega

def Legal (w : Word) : Prop :=
  let raw:=(decode w).val.1
  Degree raw ∧ Simple raw ∧ Planar raw

def toGraph (p : Transform Word List.length Word List.length) (hp : ∀ w,Legal (p.run w).val) :
    Transform Word List.length Input size := by
  let f (w : Word) : Meter Input :=
    let a:=p.run w
    let b:=decode a.val
    let g:GraphShape.Graph:=⟨b.val.1,(hp w).1,(hp w).2.1,(hp w).2.2⟩
    ⟨(g,b.val.2),a.cost+b.cost+1⟩
  refine ⟨f,?_⟩
  have first : Bound List.length (fun w=>(p.run w).val.length) :=
    p.bound.weaken (fun _=>Nat.le_add_right ..)
  have second:=decode_bound.after (fun w=>(p.run w).val) first
  apply ((p.bound.add second).add (const _ 1)).weaken
  intro w
  change dataSize (decode (p.run w).val).val+((p.run w).cost+(decode (p.run w).val).cost+1)≤_
  omega

theorem graph_data (p : Transform Word List.length Word List.length) (hp : ∀ w,Legal (p.run w).val) (w : Word) :
    (((toGraph p hp).run w).val.1.raw,((toGraph p hp).run w).val.2)=(decode (p.run w).val).val := rfl

end MostLikelyDelaunay.ClassesEncoding

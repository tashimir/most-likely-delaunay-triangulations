-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.CanonicalFraction

namespace MostLikelyDelaunay.CoordinateWriter
open WordMachine LayoutCode LayoutLists BinaryOps
open SiteFractions CanonicalFraction QueryWriter
open CompileLists (pack unpackPass)
open TMRegisterScan (record)

structure Raw where
  bits : Word
instance : Rep Raw := ⟨Raw.bits⟩
variable {α : Type} [Rep α]

def cat (x y : Op α Raw) : Op α Raw :=
  ⟨fun a=>⟨(x.val a).bits++(y.val a).bits⟩,PrecisionWords.cat x.tm y.tm,
   fun a=>by rw [PrecisionWords.cat_ok,x.run,y.run];rfl⟩
def recField (x : Op α Raw) : Op α Raw :=
  ⟨fun a=>⟨record (x.val a).bits⟩,PrecisionWords.recWord x.tm,
   fun a=>by rw [PrecisionWords.rec_ok,x.run];rfl⟩
def digits : Op N Raw := ⟨fun a=>⟨a.n.bits⟩,BuildCircuit.input.machine,fun x=>BuildCircuit.input.correct (enc x)⟩
def boolBit : Op Bool Raw := ⟨fun a=>⟨[a]⟩,BuildCircuit.input.machine,fun x=>BuildCircuit.input.correct (enc x)⟩
def pad : Op N Raw := Op.test injectN var (konst (N.mk 0)) (konst (Raw.mk [false])) digits
theorem padded (a : N) : (pad.val a).bits=QueryDigits.binary a.n := by
  obtain ⟨a⟩:=a
  rw [NumericWire.binary_padded]
  by_cases z:a=0
  · subst a;rfl
  · have e : N.mk a≠N.mk 0:=fun h=>z (congrArg N.n h)
    have ne : a.bits≠[]:=by
      intro eq;have h:=congrArg PackedAdd.value eq
      rw [PackedAdd.read_bits] at h;exact z h
    change (if N.mk a=N.mk 0 then Raw.mk [false] else Raw.mk a.bits).bits=_
    rw [ite_eq_right e]
    cases h:a.bits with
    | nil=>contradiction
    | cons=>rfl

def unsignedFields : Op Parts Raw := cat (fst.comp boolBit)
    (cat (recField (snd.L.comp pad)) (recField (snd.R.comp pad)))
def writeRat := parts.comp unsignedFields

theorem exact_rat (f : Frac) (h : proper f) : (writeRat.val f).bits=signedInput (val f) := by
  change (unsignedFields.val (parts.val f)).bits=_
  rw [reduced f h]
  change _::(record (pad.val (N.mk _)).bits++record (pad.val (N.mk _)).bits)=_
  rw [padded,padded];rfl

def pointWord : Op XY Raw := cat (konst (Raw.mk [true])) (cat (fst.comp writeRat) (snd.comp writeRat))
theorem exact_point (p : XY) (h : good p) : (pointWord.val p).bits=pairInput (xy p) := by
  change true::((writeRat.val p.1).bits++(writeRat.val p.2).bits)=_
  rw [exact_rat _ h.1,exact_rat _ h.2];rfl

private theorem readField (x rest : Word) :
    GraphScan.scan (unpackPass false) 0 (record x++rest)=
    x++GraphScan.scan (unpackPass false) 0 rest := by
  induction x with
  | nil=>rfl
  | cons b xs ih=>exact congrArg (b::·) ih
private def flatten : Op (List Raw) Raw where
  val rs:=⟨rs.flatMap Raw.bits⟩
  tm:=GraphScan.machine (unpackPass false)
  run xs:=by
    rw [GraphScan.execute_scan]
    change GraphScan.scan _ 0 (pack Raw.bits xs)=_
    induction xs with
    | nil=>rfl
    | cons x xs ih=>
      change GraphScan.scan _ 0 (record x.bits++pack Raw.bits xs)=_
      rw [readField,ih];rfl

def coords : Op (List XY) Raw := cat ((OpMap pointWord).comp flatten) (konst (Raw.mk [false]))

theorem coordinates (ps : List XY) (hp : ∀ p∈ps,good p) :
    (execute coords.tm (enc ps) []).val=coordList (ps.map xy) := by
  rw [coords.run]
  change ((ps.map pointWord.val).flatMap Raw.bits)++[false]=_
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    simp only [List.map_cons,List.flatMap_cons,List.append_assoc,coordList,exact_point p (hp p (.head _)),
      ih (fun q h=>hp q (.tail _ h))]

end MostLikelyDelaunay.CoordinateWriter

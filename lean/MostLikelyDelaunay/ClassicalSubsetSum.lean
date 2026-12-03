-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.ClassesNative
import MostLikelyDelaunay.Words
import MostLikelyDelaunay.HullLabelDecoder

namespace MostLikelyDelaunay.ClassicalSubsetSum
open Classes ClassesNative
open scoped DictPrimitives

structure Instance where
  items : List ℕ
  target : ℕ

namespace Instance

def Valid (I : Instance) : Prop := (∀ a∈I.items,0<a) ∧ 1≤I.target ∧ I.target≤I.items.sum

instance : DecidablePred Valid := fun I=>
  inferInstanceAs (Decidable ((∀ a∈I.items,0<a) ∧ 1≤I.target ∧ I.target≤I.items.sum))

def Yes (I : Instance) : Prop :=
  ∃ S : Finset (Fin I.items.length),HullDecoding.weight (fun i=>I.items[i]) S=I.target

theorem yes_iff_checkWeight (I : Instance) :
    I.Yes ↔ ∃ S,HullLabelDecoder.checkWeight (fun i : Fin I.items.length=>I.items[i]) I.target S=true := by
  simp only [Yes,HullLabelDecoder.checkWeight,decide_eq_true_eq]

end Instance

def encode (I : Instance) : Word := Words.encode (I.target::I.items)

def noInstance : Instance := ⟨[2],1⟩

def decode (w : Word) : Instance :=
  match Words.parse w with
  | some (T::as) => if (⟨as,T⟩ : Instance).Valid then ⟨as,T⟩ else noInstance
  | _ => noInstance

def SubsetSum : Language := {w | (decode w).Yes}

def SubsetSumHard : Prop :=
  ∀ L∈NativeNP,∃ f : WordMachine.Machine,∀ x,
    x∈L ↔ (decode ((WordKernel.wordMap f).run x).val).Yes

theorem noInstance_valid : noInstance.Valid :=
  ⟨by simp [noInstance],le_rfl,by decide⟩

theorem not_yes_noInstance : ¬noInstance.Yes := by
  rintro ⟨S,h⟩
  have each : ∀ i∈S,noInstance.items[i]=2 := by
    rintro ⟨k,hk⟩ _
    have : k=0 := by change k<1 at hk;omega
    subst this;rfl
  rw [HullDecoding.weight,Finset.sum_congr rfl each,Finset.sum_const,smul_eq_mul] at h
  change S.card*2=1 at h
  omega

theorem decode_of_parse {w : Word} {T : ℕ} {as : List ℕ} (e : Words.parse w=some (T::as))
    (v : (⟨as,T⟩ : Instance).Valid) : decode w=⟨as,T⟩ := by
  unfold decode
  rw [e]
  show (if (⟨as,T⟩ : Instance).Valid then (⟨as,T⟩ : Instance) else noInstance)=_
  simp only [v,↓reduceIte]

theorem decode_valid (w : Word) : (decode w).Valid := by
  unfold decode
  cases e:Words.parse w with
  | none => exact noInstance_valid
  | some vs =>
    cases vs with
    | nil => exact noInstance_valid
    | cons T as =>
      show (if (⟨as,T⟩ : Instance).Valid then (⟨as,T⟩ : Instance) else noInstance).Valid
      by_cases v : (⟨as,T⟩ : Instance).Valid
      · simp only [v,↓reduceIte]
      · simp only [v,↓reduceIte];exact noInstance_valid

theorem parse_encode (vs : List ℕ) : Words.parse (Words.encode vs)=some vs := by
  rw [←Words.read_value];exact Words.read_encode vs

theorem decode_encode {I : Instance} (h : I.Valid) : decode (encode I)=I :=
  decode_of_parse (parse_encode _) h

theorem encode_length (I : Instance) :
    (encode I).length≤2*FaceCost.width (I.target::I.items) :=
  Words.encode_length_le _

theorem mem_iff (w : Word) : w∈SubsetSum ↔ ∃ T as,Words.parse w=some (T::as) ∧
    (⟨as,T⟩ : Instance).Valid ∧ (⟨as,T⟩ : Instance).Yes := by
  constructor
  · intro h
    change (decode w).Yes at h
    unfold decode at h
    cases e:Words.parse w with
    | none => rw [e] at h;exact absurd h not_yes_noInstance
    | some vs =>
      rw [e] at h
      cases vs with
      | nil => exact absurd h not_yes_noInstance
      | cons T as =>
        change (if (⟨as,T⟩ : Instance).Valid then (⟨as,T⟩ : Instance) else noInstance).Yes at h
        by_cases v : (⟨as,T⟩ : Instance).Valid
        · simp only [v,↓reduceIte] at h;exact ⟨T,as,rfl,v,h⟩
        · simp only [v,↓reduceIte] at h;exact absurd h not_yes_noInstance
  · rintro ⟨T,as,e,v,y⟩
    change (decode w).Yes
    rw [decode_of_parse e v];exact y

theorem encode_mem_iff {I : Instance} (h : I.Valid) : encode I∈SubsetSum ↔ I.Yes := by
  change (decode (encode I)).Yes ↔ _
  rw [decode_encode h]

theorem one_mem : encode ⟨[1],1⟩∈SubsetSum :=
  (encode_mem_iff ⟨by simp,le_rfl,by decide⟩).2 ⟨Finset.univ,by decide⟩

theorem nil_not_mem : ([] : Word)∉SubsetSum := by
  intro h
  rcases (mem_iff []).1 h with ⟨T,as,e,-⟩
  rw [Words.parse] at e
  cases e

end MostLikelyDelaunay.ClassicalSubsetSum

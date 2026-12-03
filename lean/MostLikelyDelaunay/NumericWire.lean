-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.NumericFinish
import MostLikelyDelaunay.QueryWriter
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size

namespace MostLikelyDelaunay.NumericWire

open WordMachine TMCall StackTape Stacks TMTable
open TMRegisterScan QueryDigits QueryWriter NumericScale

def padded : Word → Word
  | [] => [false]
  | b::bs => b::bs

theorem binary_padded (n : ℕ) : binary n = padded n.bits := by
  by_cases z : n=0
  · subst n; rfl
  have hlo := Nat.lt_size.mpr (Nat.log2_self_le z)
  have hhi : n.size≤n.log2+1 := Nat.size_le.mpr Nat.lt_log2_self
  have hl : n.bits.length = n.log2+1 := (Nat.size_eq_bits_len n).trans (by omega)
  have pad : padded n.bits = n.bits := by
    cases he : n.bits with
    | nil => rw [he] at hl; simp at hl
    | cons b bs => rfl
  rw [pad]
  apply List.ext_getElem
  · simpa only [binary,List.length_map,List.length_range] using hl.symm
  · intro j hx hy
    simp only [binary,List.getElem_map,List.getElem_range,Nat.testBit_eq_inth,List.getI_eq_getElem _ hy]

def prepareNumerator : Code 1 := fun (q,x,_,_) =>
  if q=0 then some ⟨1,if x=none then .push false else .keep,.keep,.keep,none⟩ else none

private theorem pad_native (x r o : Word) : Contract (fromStacks prepareNumerator) 2
    ⟨x,r,[],o⟩ ⟨padded x,r,[],o⟩ := by
  apply of_steps prepareNumerator (n:=1) (i:=1) _ _
  · cases x <;> exact .more rfl (.done _)
  · rfl

private def words (first : Bool) (src other o : Word) : Data :=
  if first then ⟨src,other,[],o⟩ else ⟨other,src,[],o⟩

def writeField (first : Bool) : Code 2 := fun (q,x,r,_) =>
  let a:=if first then x else r
  if q=0 then some ⟨if a.isSome then 1 else 2,.keep,.keep,.keep,some a.isSome⟩
  else if q=1 then a.map (fun b=>⟨0,if first then .pop else .keep,if first then .keep else .pop,.keep,some b⟩)
  else none

private theorem emit_steps (first : Bool) (v other o : Word) :
    Steps (writeField first) (2*v.length+1) (frame 0 (words first v other o))
      (frame 2 (words first [] other ((record v).reverse++o))) := by
  induction v generalizing o with
  | nil => cases first <;> exact .more rfl (.done _)
  | cons b bs ih =>
    have tail := ih (b::true::o)
    have eql : (record (b::bs)).reverse++o=(record bs).reverse++(b::true::o) := by
      simp [record,List.append_assoc]
    rw [eql]
    have len : 2*(b::bs).length+1=2*bs.length+1+1+1 := by simp;omega
    rw [len]
    cases first <;> exact .more rfl (.more rfl tail)

private theorem emit_field (first : Bool) (v other o : Word) :
    Contract (fromStacks (writeField first)) (2*(2*v.length+1)) (words first v other o)
      (words first [] other ((record v).reverse++o)) := by
  apply of_steps _ _ _ (emit_steps first v other o)
  cases first <;> rfl

def scaleAndWrite : Routine := seq (seq (seq (fromStacks scaleLoop)
  (fromStacks prepareNumerator)) (fromStacks (writeField true))) (fromStacks (writeField false))

theorem writes_scale (q : ℚ) (fuel o : Word) :
    let z:= q*2^fuel.length
    let t:=2*fuel.length+2*(2*(binary z.num.natAbs).length+1)+2*(2*(binary z.den).length+1)+5
    Contract scaleAndWrite t (tapes q fuel (decide (q.num<0)::o))
      ⟨[],[],[],(signedInput z).reverse++o⟩ := by
  intro z t
  let s:=decide (q.num<0)::o
  let a:=binary z.num.natAbs
  let b:=binary z.den
  have h₁ := exact_scale q fuel s
  have h₂ := pad_native z.num.natAbs.bits z.den.bits s
  have pa : padded z.num.natAbs.bits = a := (binary_padded _).symm
  have pb : z.den.bits=b := by
    have ne := z.den_nz
    have zp := Nat.lt_size.mpr (Nat.log2_self_le ne)
    have len := Nat.size_eq_bits_len z.den
    unfold b; rw [binary_padded]
    cases eqn : z.den.bits with
    | nil => rw [eqn] at len; simp at len; omega
    | cons => rfl
  rw [pa] at h₂
  have h₃:=emit_field true a z.den.bits s
  have h₄:=emit_field false z.den.bits [] ((record a).reverse++s)
  have result:=((h₁.seq h₂).seq h₃).seq h₄
  change Contract scaleAndWrite _ _ ⟨[],[],[],(record z.den.bits).reverse++((record a).reverse++s)⟩ at result
  rw [pb] at result
  have sign : decide (z.num<0)=decide (q.num<0) := by
    simp only [show (z.num<0 ↔ q.num<0) from NumericFinish.scale_sign q fuel.length]
  have string : (signedInput z).reverse++o=(record b).reverse++((record a).reverse++s) := by
    simp only [signedInput,a,b,s,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.singleton_append,sign]
  rw [string]
  have ticks : t = 2*fuel.length+(2+1)+(2*(2*a.length+1)+1)+(2*(2*b.length+1)+1) := by
    dsimp only [t,a,b]; omega
  rw [ticks]
  exact result

private def copySign : Code 1 := fun (state,_,_,w) =>
  if state=0 then w.map (fun b => ⟨1,.keep,.keep,.pop,some b⟩) else none

def signedScaleAndWrite : Routine := seq (fromStacks copySign) scaleAndWrite

private theorem binary_size (n : ℕ) : (binary n).length ≤ n.bits.length+1 := by
  rw [binary_padded]
  cases n.bits <;> simp [padded]

theorem native_exact (q : ℚ) (fuel o : Word) :
    ∃ t ≤ 6*fuel.length + 4*(q.num.natAbs.bits.length+q.den.bits.length) + 20,
      Contract signedScaleAndWrite t (tapes q (decide (q.num<0)::fuel) o)
        ⟨[],[],[],(signedInput (q*2^fuel.length)).reverse++o⟩ := by
  let b:=decide (q.num<0)
  have hs : Contract (fromStacks copySign) 2 (tapes q (b::fuel) o) (tapes q fuel (b::o)) := by
    apply of_steps copySign (n:=1) (i:=1) _ _
    · exact .more rfl (.done _)
    · rfl
  have run:=hs.seq (writes_scale q fuel o)
  refine ⟨_,?_,run⟩
  have digits:=digits_bound q fuel.length
  have hn:=binary_size (q*2^fuel.length).num.natAbs
  have hd:=binary_size (q*2^fuel.length).den
  omega

end MostLikelyDelaunay.NumericWire

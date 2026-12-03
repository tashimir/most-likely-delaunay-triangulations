-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CompileSiteRows
import MostLikelyDelaunay.QueryWriter

namespace MostLikelyDelaunay.CompileRowBits
open WordMachine FaceCost CompileStructural CompileLists
open CompileSiteRows CellsTranslate
open QueryWriter (signedInput)
open GridCurves

def Linear [Width α] (a : Encoding α) (C : ℕ) := ∀ x, (a x).length ≤ C*(width x+1)

theorem prod_bound [Width α] [Width β] {a : Encoding α} {b : Encoding β} {A B}
    (ha : Linear a A) (hb : Linear b B) : Linear (prod a b) (2*A+B+1) := by
  rintro ⟨x,y⟩
  change (TMRegisterScan.record (a x)++b y).length ≤ (2*A+B+1)*(width x+width y+1+1)
  rw [List.length_append,Bootstrap.record_size]
  nlinarith only [ha x,hb y,Nat.zero_le (A*width y),Nat.zero_le (B*width x),
    Nat.zero_le A,Nat.zero_le B,Nat.zero_le (width x),Nat.zero_le (width y)]

theorem list_bound [Width α] {a : Encoding α} {A} (ha : Linear a A) :
    Linear (pack a) (2*A+1) := by
  intro xs
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change (TMRegisterScan.record (a x)++pack a xs).length ≤ (2*A+1)*(width x+1+width xs+1)
    rw [List.length_append,Bootstrap.record_size]
    nlinarith only [ha x,ih,Nat.zero_le (width x)]

theorem rational_bound : Linear signedInput 7 := by
  intro q
  have eq : (signedInput q).length=CompletionBudget.qbits q := by
    simp only [signedInput,List.length_cons,List.length_append,Bootstrap.record_size,
      QueryDigits.binary,List.length_map,List.length_range,CompletionBudget.qbits]
    omega
  rw [eq]
  have h := LayoutBitBound.qbits_width q
  omega

def point : Encoding Point := prod signedInput signedInput

theorem point_bound : Linear point 22 := prod_bound rational_bound rational_bound

def input : Encoding (List Tagged) := pack (tagEnc signedInput point)

theorem input_bound : Linear input 303 :=
  list_bound (prod_bound rational_bound (prod_bound (list_bound point_bound) (list_bound point_bound)))

def machine : Machine := (CompileSiteRows.allData signedInput point).machine

theorem exact (xs : List Tagged) :
    (execute machine (input xs) []).val=pack point (CellsTranslate.allData.val xs) :=
  (CompileSiteRows.allData signedInput point).correct xs

theorem bit_cost : ∃ C d : ℕ, ∀ xs : List Tagged,
    (execute machine (input xs) []).val.length+(execute machine (input xs) []).cost ≤ C*(width xs+1)^d := by
  obtain ⟨C,d,h⟩ := cost machine
  refine ⟨C*304^d,d,fun xs=>?_⟩
  have b : (input xs).length+0+1≤304*(width xs+1) := by have := input_bound xs; omega
  calc _ ≤ C*((input xs).length+0+1)^d := h _ []
       _ ≤ C*(304*(width xs+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b d)
       _ = _ := by rw [mul_pow,Nat.mul_assoc]

end MostLikelyDelaunay.CompileRowBits

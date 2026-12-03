-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.MapEnv
import MostLikelyDelaunay.PrecisionWords

namespace MostLikelyDelaunay.CutMap
open WordMachine CompileStructural CompileLists CompilePair
open Fold (thenDo)

def flatten := GraphScan.machine (unpackPass false)

theorem flatten_ok (enc : Encoding γ) (xs : List (List γ)) :
    (execute flatten (pack (pack enc) xs) []).val=pack enc xs.flatten := by
  let _ : FaceCost.Width γ:=⟨fun _=>1⟩
  exact (CompileLists.flatten enc).correct xs

def machine (p : Machine) := thenDo (MapEnv.machine p) flatten

theorem exact_flatMap (a : Encoding α) (b : Encoding β) (c : Encoding γ)
    (f : α→β→List γ) (p : Machine)
    (point : ∀ e x,(execute p (pairWord (a e) (b x)) []).val=pack c (f e x))
    (e : α) (xs : List β) :
    (execute (machine p) (pairWord (a e) (pack b xs)) []).val=pack c (xs.flatMap (f e)) := by
  rw [machine,thenDo,Compose.exact_result,MapEnv.exact_map a b (pack c) f p point,flatten_ok]
  rfl

theorem exact_filterMap (a : Encoding α) (b : Encoding β) (c : Encoding γ)
    (f : α→β→Option γ) (p : Machine)
    (point : ∀ e x,(execute p (pairWord (a e) (b x)) []).val=pack c (f e x).toList)
    (e : α) (xs : List β) :
    (execute (machine p) (pairWord (a e) (pack b xs)) []).val=pack c (xs.filterMap (f e)) := by
  rw [exact_flatMap a b c (fun e x=>(f e x).toList) p point]
  congr 1
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases q:f e x <;> simp [q,ih]

end MostLikelyDelaunay.CutMap

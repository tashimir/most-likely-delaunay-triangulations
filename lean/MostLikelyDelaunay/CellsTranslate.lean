-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SingleAssembly
import MostLikelyDelaunay.FaceCostGeometry

namespace MostLikelyDelaunay.CellsTranslate
open GridCurves FaceCost FaceCost.Code RationalClearance RationalClearanceBits
open Separate

abbrev Row := List Point × List Point
abbrev Tagged := ℚ × Row

private theorem ceiling (q : ℚ) : ⌈|q|⌉₊ ≤ height q := by
  apply Nat.ceil_le.mpr
  have den : (1:ℚ)≤(q.den:ℚ) := by exact_mod_cast q.den_pos
  have frac : |q|= (q.num.natAbs:ℚ)/(q.den:ℚ) := by
    calc |q|=|(q.num:ℚ)/(q.den:ℚ)| := congrArg abs q.num_div_den.symm
      _ = _ := by rw [abs_div,abs_of_nonneg (by positivity : 0≤(q.den:ℚ)),Nat.cast_natAbs,Int.cast_abs]
  rw [frac]
  exact (div_le_self (by positivity) den).trans (by exact_mod_cast (le_max_left q.num.natAbs q.den))

def radiusNat (xs : List Point) := xs.foldr (fun x r => max ⌈|x.1|⌉₊ r) 0

private theorem max_bound (xs : List Point) (N : ℕ) (h : ∀ p∈xs,width p.1≤N) :
    radiusNat xs≤2^N := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    apply max_le
    · exact (ceiling x.1).trans ((ratBound x.1).trans (Nat.pow_le_pow_right (by decide) (h _ (.head _))))
    · exact ih (fun _ hx => h _ (.tail _ hx))

def radiusOp : Code (List Point) ℚ where
  val xs := (radiusNat xs:ℚ)
  cost xs := 8*(xs.length+1)*arithP.atN (2*width xs+3)
  cap := .plus (.plus .var (.k 1)) (.times (.times (.k 8) (.plus .var (.k 1)))
    (.comp arithP (.plus (.times (.k 2) .var) (.k 3))))
  valid xs := by
    have h:=max_bound xs (width xs) (fun ⟨x,y⟩ hx => (show width x≤width (x,y) by change _≤width x+width y+1;omega).trans (width_le_of_mem hx))
    have w : bounded ((radiusNat xs:ℕ):ℚ) (width xs) := by
      simpa only [bounded,height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,max_le_iff] using
        And.intro h (Nat.one_le_pow (width xs) 2 (by decide))
    exact Nat.add_le_add (widthBound w) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8
      (Nat.add_le_add_right (length_le_width xs) 1)))

def project (f : Code Tagged (List Point)) : Code (List Tagged) (List Point) :=
  compose concatC (compose (mapC (compose f sndC)) (pair (constC true) idC))

def allData : Code (List Tagged) (List Point) :=
  compose appendC (pair (project (left sndC)) (project (right sndC)))
def radiusCode : Code (List Tagged) ℚ := compose radiusOp allData

def move (side : Code Tagged (List Point)) : Code (ℚ × Tagged) (List Point) :=
  let delta : Code (ℚ×Tagged) ℚ := mul (add (mul (constC 2) fstC) (constC 4)) (left sndC)
  compose (mapC (pair (add (left sndC) fstC) (right sndC))) (pair delta (compose side sndC))

def one (side : Code Tagged (List Point)) : Code (ℚ × List Tagged) (List Point) :=
  compose concatC (mapC (move side))

def translated : Code (ℚ × List Tagged) Row := pair (one (left sndC)) (one (right sndC))

def tagged {k : ℕ} (ps cs : Family k) :=
  (List.finRange k).map (fun i => ((i.val:ℚ),(ps i,cs i)))

theorem radius_exact {k : ℕ} (ps cs : Family k) : radiusCode.val (tagged ps cs)=(radius ps cs:ℚ) := by
  change (radiusNat (((tagged ps cs).map (fun r => r.2.1)).flatten ++
     ((tagged ps cs).map (fun r => r.2.2)).flatten):ℚ) = _
  simp only [tagged,List.map_map,Function.comp_def,radiusNat,Separate.radius,join,List.flatMap_def]

theorem translated_exact {k : ℕ} (ps cs : Family k) (r : ℕ) :
    translated.val ((r:ℚ),tagged ps cs)=(records r ps,records r cs) := by
  have action (i : Fin k) : shift r i=fun b => (b.1+(2*(r:ℚ)+4)*i.val,b.2) := by
    funext b; simp [Separate.shift]
  apply Prod.ext <;>
    change (((tagged ps cs).map _).flatten)=_ <;>
    simp [tagged,records,join,List.flatMap_def,Function.comp_def,action,move,Code.compose,Code.mapC,Code.pair,
      Code.fstC,Code.sndC,Code.left,Code.right,Code.add,Code.mul,Code.constC,Code.addOp,Code.mulOp,Code.primitive]

end MostLikelyDelaunay.CellsTranslate

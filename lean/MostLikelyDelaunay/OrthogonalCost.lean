-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.OrthogonalVisibility
import MostLikelyDelaunay.BitArithmeticFace
import MostLikelyDelaunay.CatalogueLists

namespace MostLikelyDelaunay.OrthogonalCost

open FaceCost FaceCost.Code BitArithmeticWords
open OrthogonalVisibility (Bars)

def ticks [Width α] (k : ℕ) : List α → Meter ℕ
  | [] => ⟨0,1⟩
  | _::xs =>
    let t := ticks k xs
    let z := ripple false k t.val 1 0
    ⟨z.val.1,t.cost+z.cost+2⟩

private theorem ticks_value [Width α] {k : ℕ} (xs : List α) (h : xs.length < 2^k) :
    (ticks k xs).val=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have le : xs.length+1 < 2^k := h
    change (ripple false k (ticks k xs).val 1 0).val.1=xs.length+1
    rw [ih (by omega),add_exact k _ _ le]

private theorem ticks_cost [Width α] (k : ℕ) (xs : List α) :
    (ticks k xs).cost=xs.length*(24*k+4)+1 := by
  induction xs with
  | nil => simp [ticks]
  | cons _ xs ih =>
    simp only [ticks,ih,ripple_cost,List.length_cons,Nat.add_mul,one_mul]
    omega

def lengthC [Width α] : Code (List α) ℚ where
  val xs := (xs.length:ℚ)
  cost xs := (ticks (width xs+1) xs).cost + 3*width xs+8
  cap := .plus (.plus .var (.k 2)) (.plus (.plus (.times .var (.plus (.times (.k 24)
    (.plus .var (.k 1))) (.k 4))) (.times (.k 3) .var)) (.k 9))
  valid xs := by
    have len := length_le_width xs
    have exp : xs.length ≤ 2^(width xs+1) := len.trans (Nat.lt_two_pow_self.trans (by
      rw [pow_succ]; have := Nat.one_le_two_pow (n:=width xs); omega)).le
    have w := widthBound (q:=(xs.length:ℚ)) (B:=width xs+1) (by
      simpa [RationalClearanceBits.bounded,RationalClearance.height] using
        (max_le exp (Nat.one_le_two_pow (n:=width xs+1))))
    rw [ticks_cost]
    dsimp [P.atN]
    have := Nat.mul_le_mul_right (24*(width xs+1)+4) len
    omega

theorem length_bits [Width α] (xs : List α) :
    ((ticks (width xs+1) xs).val : ℚ)=lengthC.val xs := by
  change ((ticks (width xs+1) xs).val:ℚ)=(xs.length:ℚ)
  rw [ticks_value]
  exact (length_le_width xs).trans_lt (by
    have h := Nat.lt_two_pow_self (n:=width xs+1); omega)

def rankC : Code (ℚ × List ℚ) ℚ := compose lengthC
  (CatalogueLists.filterWith sndC (ltQ sndC (left fstC)))

theorem rank_value (q : ℚ) (xs : List ℚ) :
    rankC.val (q,xs)=(OrthogonalVisibility.rank q xs : ℚ) := by
  unfold rankC
  rw [show ∀ z : ℚ × List ℚ, (compose lengthC
    (CatalogueLists.filterWith sndC (ltQ sndC (left fstC)))).val z =
    (((CatalogueLists.filterWith sndC (ltQ sndC (left fstC)) : Code (ℚ × List ℚ) (List ℚ)).val z).length:ℚ)
    from fun _ => rfl,CatalogueLists.filter_val]
  change ((xs.filter (fun x => decide (x<q))).length:ℚ) = _
  suffices (xs.filter (fun x => decide (x<q))).length=OrthogonalVisibility.rank q xs by exact_mod_cast this
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x<q <;> simp [h,OrthogonalVisibility.rank,ih,Nat.add_comm]

def appendC [Width α] : Code (List α × List α) (List α) :=
  ⟨fun z => z.1++z.2,width,.times (.k 2) .var,fun ⟨a,b⟩ => by
    have h := CatalogueLists.append_width a b
    change width (a++b)+(width a+width b+1) ≤ 2*(width a+width b+1)
    omega⟩

abbrev Rows := List (ℚ × ℚ)
abbrev Input := (List ℚ × List ℚ) × (Rows × Rows)
abbrev Output := (List ℚ × List ℚ) × (List ℚ × List ℚ)

def data {n m} (D : Bars n m) : Input :=
  ((List.ofFn D.left,List.ofFn D.right),
    (List.ofFn (fun v => ((v.val:ℚ),D.level v)), List.ofFn (fun e => ((e.val:ℚ),D.column e))))

def lows : Code Input (List ℚ) := left fstC
def highs : Code Input (List ℚ) := right fstC
def hRows : Code Input Rows := left sndC
def xRows : Code Input Rows := right sndC
def heights : Code Input (List ℚ) := mapWith hRows (right sndC)
def columns : Code Input (List ℚ) := mapWith xRows (right sndC)
def xs : Code Input (List ℚ) := compose appendC (pair (compose appendC (pair lows highs)) columns)
def xStride : Code Input ℚ := add (compose lengthC xRows) (constC 2)
def yStride : Code Input ℚ := add (compose lengthC hRows) (constC 1)

def scaledRank [Width α] (pool : Code α (List ℚ)) (key stride offset : Code α ℚ) : Code α ℚ :=
  mul (constC 100) (add (mul stride (compose rankC (pair key pool))) offset)

theorem scaledRank_val [Width α] (pool : Code α (List ℚ)) (key stride offset : Code α ℚ) (z : α) :
    (scaledRank pool key stride offset).val z =
    100*(stride.val z*(OrthogonalVisibility.rank (key.val z) (pool.val z):ℚ)+offset.val z) := by
  change 100*(stride.val z*rankC.val (key.val z,pool.val z)+offset.val z)=_
  rw [rank_value]

def normalize : Code Input Output :=
  pair (pair (mapWith lows (scaledRank (compose xs fstC) sndC (compose xStride fstC) (constC 0)))
    (mapWith highs (scaledRank (compose xs fstC) sndC (compose xStride fstC)
      (compose (add (compose lengthC xRows) (constC 1)) fstC))))
    (pair (mapWith hRows (scaledRank (compose heights fstC) (right sndC)
      (compose yStride fstC) (left sndC)))
    (mapWith xRows (scaledRank (compose xs fstC) (right sndC) (compose xStride fstC)
      (add (left sndC) (constC 1)))))

private theorem valPair [Width α] [Width β] [Width γ] (f : Code α β) (g : Code α γ) (a : α) :
    (pair f g).val a = (f.val a,g.val a) := rfl
private theorem valMap [Width α] [Width β] [Width γ] (f : Code α (List β)) (g : Code (α×β) γ) (a : α) :
    (mapWith f g).val a = (f.val a).map (fun b => g.val (a,b)) := rfl
private theorem valComp [Width α] [Width β] [Width γ] (f : Code β γ) (g : Code α β) (a : α) :
    (compose f g).val a = f.val (g.val a) := rfl
private theorem valAdd [Width α] (f g : Code α ℚ) (a : α) : (add f g).val a = f.val a+g.val a := rfl

theorem normalize_exact {n m} (D : Bars n m) :
    normalize.val (data D) =
    ((List.ofFn (fun v => (OrthogonalVisibility.left D v : ℚ)),
      List.ofFn (fun v => (OrthogonalVisibility.right D v : ℚ))),
     (List.ofFn (fun v => (OrthogonalVisibility.level D v : ℚ)),
      List.ofFn (fun e => (OrthogonalVisibility.column D e : ℚ)))) := by
  have map2 {k} (f : Fin k → ℚ×ℚ) : (List.ofFn f).map Prod.snd = List.ofFn (fun i => (f i).2) :=
    List.map_ofFn ..
  have hp : heights.val (data D)=OrthogonalVisibility.ys D := by
    change (List.ofFn _).map Prod.snd=List.ofFn D.level
    exact map2 _
  have xp : xs.val (data D)=OrthogonalVisibility.xs D := by
    change List.ofFn D.left ++ List.ofFn D.right ++ (List.ofFn _).map Prod.snd=_
    rw [map2]; rfl
  simp only [normalize,valPair,valMap,scaledRank_val,valComp,valAdd]
  simp only [lows,highs,hRows,xRows,data,xStride,yStride,add,Code.left,Code.right,
    compose,fstC,sndC,constC,pair,addOp,primitive,lengthC,List.length_ofFn] at *
  simp only [hp,xp,List.map_ofFn,Function.comp_def,OrthogonalVisibility.left,
    OrthogonalVisibility.right,OrthogonalVisibility.column,OrthogonalVisibility.level,
    OrthogonalVisibility.xbase,OrthogonalVisibility.ybase,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_one,add_zero]
  congr 1 <;> congr 1 <;> congr 1 <;> funext i <;> ring

theorem normalize_time : ∃ c d : ℕ, ∀ z : Input,
    width (normalize.val z)+normalize.cost z ≤ c*(width z+1)^d := by
  obtain ⟨c,d,h⟩ := normalize.cap.power
  exact ⟨c,d,fun z => (normalize.valid z).trans (h _)⟩

end MostLikelyDelaunay.OrthogonalCost

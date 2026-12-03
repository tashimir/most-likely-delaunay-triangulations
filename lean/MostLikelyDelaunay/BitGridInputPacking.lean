-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutFromGrid

namespace MostLikelyDelaunay.BitGridInputPacking

open PlaneLayoutGrid RoutingInput

def prior (cs : List ℕ) (k : ℕ) := (cs.filter (fun j => decide (j < k))).length
def count (cs : List ℕ) (k : ℕ) := (cs.filter (fun j => decide (j=k))).length

theorem separation (cs : List ℕ) {i j : ℕ} (h : i<j) :
    prior cs i + count cs i ≤ prior cs j := by
  induction cs with
  | nil => simp [prior,count]
  | cons x xs ih =>
    by_cases l : x < i
    · have eq : x≠i := l.ne
      have r : x < j := l.trans h
      simp [prior,count,l,eq,r] at ih ⊢; omega
    · by_cases eq : x=i
      · subst x; simp [prior,count,h] at ih ⊢; omega
      · by_cases r : x < j
        · dsimp [prior,count] at ih ⊢
          simp [l,eq,r]; omega
        · simpa [prior,count,l,eq,r] using ih

theorem prefix_width (cs : List ℕ) (k : ℕ) : prior cs k+count cs k≤cs.length := by
  induction cs with
  | nil => simp [prior,count]
  | cons x xs ih =>
    by_cases l : x<k
    · have ne:=l.ne
      simp [prior,count,l,ne] at ih ⊢; omega
    · by_cases eq : x=k
      · subst x; simp [prior,count] at ih ⊢; omega
      · dsimp [prior,count] at ih ⊢
        simp [l,eq]; omega

structure Pieces (n m : ℕ) where
  g : Edges n m
  group : Fin n → ℕ
  x : Fin n → ℕ
  y : Fin n → ℕ
  stays : ∀ e, group (g e).1 = group (g e).2
  loopless : ∀ e, (g e).1 ≠ (g e).2
  localInjective : ∀ u v, group u=group v → x u=x v → y u=y v → u=v
  narrow : ∀ v, x v<2*count (List.ofFn group) (group v)
  short : ∀ v, y v≤2*count (List.ofFn group) (group v)
  clear : ∀ a b : Fin m, a≠b → group (g a).1=group (g b).1 → ∀ s t : ℚ,
    0≤s → s≤1 → 0≤t → t≤1 →
    mix (x (g a).1) (x (g a).2) s=mix (x (g b).1) (x (g b).2) t →
    mix (y (g a).1) (y (g a).2) s=mix (y (g b).1) (y (g b).2) t →
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)

def offset (P : Pieces n m) (k : ℕ) := 2*prior (List.ofFn P.group) k
def span (P : Pieces n m) (k : ℕ) := 2*count (List.ofFn P.group) k
def horizontal (P : Pieces n m) (v : Fin n) := offset P (P.group v)+P.x v

private theorem apart (P : Pieces n m) {i j : ℕ} (h : i<j) :
    offset P i+span P i≤offset P j := by
  dsimp only [offset,span]; have := separation (List.ofFn P.group) h; omega

theorem grid_size (P : Pieces n m) (v : Fin n) : horizontal P v<2*n ∧ P.y v≤2*n := by
  have b := prefix_width (List.ofFn P.group) (P.group v)
  rw [List.length_ofFn] at b
  have x := P.narrow v
  have y := P.short v
  unfold horizontal offset; omega

private theorem ordered (P : Pieces n m) {u v : Fin n} (h : P.group u<P.group v) :
    horizontal P u<horizontal P v := by
  have hs := apart P h
  change offset P (P.group u) + 2*count _ _ ≤ _ at hs
  have hx := P.narrow u
  unfold horizontal; omega

def drawing (P : Pieces n m) : GridInput n m where
  g := P.g
  x := horizontal P
  y := P.y
  distinct := by
    intro u v eq
    have ex := congrArg Prod.fst eq
    have ey := congrArg Prod.snd eq
    change horizontal P u=horizontal P v at ex
    rcases lt_trichotomy (P.group u) (P.group v) with h|h|h
    · exact ((ordered P h).ne ex).elim
    · apply P.localInjective _ _ h _ ey
      unfold horizontal at ex; rw [h] at ex; omega
    · exact ((ordered P h).ne ex.symm).elim
  loopless := P.loopless

private theorem shifted (P : Pieces n m) (e : Fin m) (t : ℚ) :
    mix (horizontal P (P.g e).1) (horizontal P (P.g e).2) t =
      offset P (P.group (P.g e).1)+mix (P.x (P.g e).1) (P.x (P.g e).2) t := by
  simp only [horizontal,Nat.cast_add,←P.stays e,mix]; ring

private theorem interval {a b t w : ℚ} (ha : 0≤a) (hb : 0≤b) (ta : 0≤t) (tb : t≤1)
    (smallA : a<w) (smallB : b<w) : 0≤mix a b t ∧ mix a b t<w := by
  have h0 : 0≤1-t := sub_nonneg.mpr tb
  have convex : mix a b t = (1-t)*a+t*b := by unfold mix; ring
  rw [convex]
  refine ⟨add_nonneg (mul_nonneg h0 ha) (mul_nonneg ta hb),?_⟩
  rcases eq_or_lt_of_le ta with ht|ht
  · subst t; simpa using smallA
  · nlinarith only [mul_nonneg h0 (sub_nonneg.mpr smallA.le),mul_pos ht (sub_pos.mpr smallB)]

private theorem inside (P : Pieces n m) (e : Fin m) {t : ℚ} (ta : 0≤t) (tb : t≤1) :
    let k := P.group (P.g e).1
    let x := mix (horizontal P (P.g e).1) (horizontal P (P.g e).2) t
    (offset P k:ℚ)≤x ∧ x<(offset P k:ℚ)+span P k := by
  dsimp only
  rw [shifted]
  have a : P.x (P.g e).1<span P (P.group (P.g e).1) := P.narrow _
  have b : P.x (P.g e).2<span P (P.group (P.g e).1) := by
    rw [P.stays e]; exact P.narrow _
  have h := interval (a:=(P.x (P.g e).1:ℚ)) (b:=(P.x (P.g e).2:ℚ)) (w:=(span P (P.group (P.g e).1):ℚ))
    (by positivity) (by positivity) ta tb (by exact_mod_cast a) (by exact_mod_cast b)
  exact ⟨le_add_of_nonneg_right h.1,add_lt_add_right h.2 _⟩

theorem plane (P : Pieces n m) : meetsOnlyAtEnds (drawing P) := by
  intro a b diff s t sa sb ta tb hx hy
  change mix (horizontal P (P.g a).1) (horizontal P (P.g a).2) s =
    mix (horizontal P (P.g b).1) (horizontal P (P.g b).2) t at hx
  have ia := inside P a sa sb
  have ib := inside P b ta tb
  dsimp only at ia ib
  have same : P.group (P.g a).1=P.group (P.g b).1 := by
    rcases lt_trichotomy (P.group (P.g a).1) (P.group (P.g b).1) with h|h|h
    · have gap : (offset P (P.group (P.g a).1):ℚ)+span P (P.group (P.g a).1)≤offset P (P.group (P.g b).1) := by exact_mod_cast apart P h
      linarith only [ia.2,ib.1,hx,gap]
    · exact h
    · have gap : (offset P (P.group (P.g b).1):ℚ)+span P (P.group (P.g b).1)≤offset P (P.group (P.g a).1) := by exact_mod_cast apart P h
      linarith only [ia.1,ib.2,hx,gap]
  apply P.clear a b diff same s t sa sb ta tb _ hy
  rw [shifted,shifted,same] at hx
  exact add_left_cancel hx

end MostLikelyDelaunay.BitGridInputPacking

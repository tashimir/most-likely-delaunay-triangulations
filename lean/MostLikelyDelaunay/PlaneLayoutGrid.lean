-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutCompletion

namespace MostLikelyDelaunay.PlaneLayoutGrid

open RoutingInput PlaneLayoutDrawing PlaneLayoutSegments DrawingToCells ContactLayoutFromDrawing

def mix (a b t : ℚ) := a+t*(b-a)

structure GridInput (n m : ℕ) where
  g : Edges n m
  x : Fin n → ℕ
  y : Fin n → ℕ
  distinct : Function.Injective (fun v => (x v,y v))
  loopless : ∀ e, (g e).1≠(g e).2

def meetsOnlyAtEnds (P : GridInput n m) := ∀ a b : Fin m, a≠b → ∀ s t : ℚ,
  0≤s → s≤1 → 0≤t → t≤1 →
  mix (P.x (P.g a).1) (P.x (P.g a).2) s=mix (P.x (P.g b).1) (P.x (P.g b).2) t →
  mix (P.y (P.g a).1) (P.y (P.g a).2) s=mix (P.y (P.g b).1) (P.y (P.g b).2) t →
  (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)

def stride (P : GridInput n m) := 1+Finset.univ.sup P.x
def row (P : GridInput n m) (v : Fin n) := stride P*P.y v+P.x v

theorem rows (P : GridInput n m) : Function.Injective (row P) := by
  have bound (v : Fin n) : P.x v<stride P := by
    have le := Finset.le_sup (f:=P.x) (Finset.mem_univ v)
    unfold stride; omega
  have mono {a b : Fin n} (ab : P.y a<P.y b) : row P a<row P b := by
    have e := Nat.mul_le_mul_left (stride P) ab
    change stride P*(P.y a+1)≤stride P*P.y b at e
    rw [Nat.mul_add,Nat.mul_one] at e
    dsimp only [row]; have := bound a; omega
  intro a b same
  have y : P.y a=P.y b := by
    rcases lt_trichotomy (P.y a) (P.y b) with h|h|h
    · exact ((mono h).ne same).elim
    · exact h
    · exact ((mono h).ne same.symm).elim
  have xx : P.x a=P.x b := by unfold row at same; rw [y] at same; omega
  exact P.distinct (Prod.ext xx y)

def lower (P : GridInput n m) (e : Fin m) := if row P (P.g e).1<row P (P.g e).2 then (P.g e).1 else (P.g e).2
def upper (P : GridInput n m) (e : Fin m) := if row P (P.g e).1<row P (P.g e).2 then (P.g e).2 else (P.g e).1

def drawing (P : GridInput n m) : Drawing n m where
  row := row P
  coord v := P.x v
  lo := lower P
  hi := upper P
  up e := by
    have diff := (rows P).ne (P.loopless e)
    unfold lower upper
    split <;> omega

theorem represents (P : GridInput n m) : Represents (bars (drawing P)) P.g := by
  intro e
  change (lower P e=_ ∧ upper P e=_) ∨ (lower P e=_ ∧ upper P e=_)
  unfold lower upper; split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

private theorem exchange (p q s : ℚ) : mix q p s = mix p q (1-s) := by unfold mix; ring

private def original (P : GridInput n m) (e : Fin m) (s : ℚ) :=
  if row P (P.g e).1<row P (P.g e).2 then s else 1-s

private theorem oriented (P : GridInput n m) (e : Fin m) (s : ℚ) (c : Fin n → ℕ) :
    mix (c (lower P e)) (c (upper P e)) s =
    mix (c (P.g e).1) (c (P.g e).2) (original P e s) := by
  unfold lower upper original
  split
  · rfl
  · exact exchange ..

private theorem parameter (P : GridInput n m) (e : Fin m) (h : ℚ) (alive : active (tracks (drawing P)) e h) :
    ∃ t : ℚ, 0≤t ∧ t≤1 ∧ mix (row P (lower P e)) (row P (upper P e)) t=h ∧
      mix (P.x (lower P e)) (P.x (upper P e)) t=PlaneLayoutSegments.x (tracks (drawing P)) e h := by
  let a := lower P e; let b := upper P e
  have up : row P a<row P b := (drawing P).up e
  have rise : 0 < (row P b:ℚ)-row P a := sub_pos.mpr (by exact_mod_cast up)
  change (row P a:ℚ)≤h ∧ h≤row P b at alive
  let t := (h-row P a)/((row P b:ℚ)-row P a)
  refine ⟨t,div_nonneg (sub_nonneg.mpr alive.1) rise.le,(div_le_one rise).mpr (by linarith [alive.2]),?_,?_⟩
  · change (row P a:ℚ)+t*((row P b:ℚ)-row P a)=h
    dsimp [t]; rw [div_mul_cancel₀ _ rise.ne']; ring
  · change (P.x a:ℚ)+t*((P.x b:ℚ)-P.x a)=
        (P.x a:ℚ)-row P a*slope (drawing P) e+h*slope (drawing P) e
    change _ = (P.x a:ℚ)-row P a*(((P.x b:ℚ)-P.x a)/((row P b:ℚ)-row P a))+
      h*(((P.x b:ℚ)-P.x a)/((row P b:ℚ)-row P a))
    dsimp [t]; ring

private theorem back (P : GridInput n m) {a b : Fin m} {s t : ℚ} (sa : 0≤s) (sb : s≤1)
    (ta : 0≤t) (tb : t≤1) (ok : meetsOnlyAtEnds P) (ne : a≠b)
    (sameX : mix (P.x (lower P a)) (P.x (upper P a)) s=mix (P.x (lower P b)) (P.x (upper P b)) t)
    (sameY : mix (P.y (lower P a)) (P.y (upper P a)) s=mix (P.y (lower P b)) (P.y (upper P b)) t) :
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  rw [oriented,oriented] at sameX sameY
  have unit (e : Fin m) (u : ℚ) (lo : 0≤u) (hi : u≤1) : 0≤original P e u ∧ original P e u≤1 := by
    unfold original; split <;> constructor <;> linarith
  have za := unit a s sa sb; have zb := unit b t ta tb
  obtain ⟨ea,eb⟩ := ok a b ne _ _ za.1 za.2 zb.1 zb.2 sameX sameY
  have refl' (e : Fin m) (u : ℚ) (h : original P e u=0 ∨ original P e u=1) : u=0 ∨ u=1 := by
    unfold original at h; split at h
    · exact h
    · rcases h with h|h
      · right; linarith
      · left; linarith
  exact ⟨refl' _ _ ea,refl' _ _ eb⟩

theorem no_crossings (P : GridInput n m) (ok : meetsOnlyAtEnds P) : Noncrossing (tracks (drawing P)) := by
  intro a b ne y A B same
  obtain ⟨s,sa,sb,hs,xs⟩ := parameter P a y A
  obtain ⟨t,ta,tb,ht,xt⟩ := parameter P b y B
  have hx := xs.trans (same.trans xt.symm)
  have linear (a b : Fin n) (t : ℚ) :
      mix (row P a) (row P b) t = stride P*mix (P.y a) (P.y b) t + mix (P.x a) (P.x b) t := by
    dsimp [mix,row]; push_cast; ring
  have s' := hs.trans ht.symm
  rw [linear,linear,hx] at s'
  have pos : 0<(stride P:ℚ) := by exact_mod_cast (by unfold stride; omega : 0<stride P)
  have hy := (mul_left_cancel₀ pos.ne') (add_right_cancel s')
  obtain ⟨a0,b0⟩ := back P sa sb ta tb ok ne hx hy
  have end' (e : Fin m) (v : ℚ) (h : mix (row P (lower P e)) (row P (upper P e)) v=y) (bound : v=0 ∨ v=1) :
      endpoint (tracks (drawing P)) e y := by
    rcases bound with rfl|rfl
    · left; change y=(row P (lower P e):ℚ); simpa [mix] using h.symm
    · right; change y=(row P (upper P e):ℚ); simpa [mix] using h.symm
  exact ⟨end' _ _ hs a0,end' _ _ ht b0⟩

theorem conditional_layout (P : GridInput n m) (ok : meetsOnlyAtEnds P) (cubic : Cubic P.g) :
    OrthogonalVisibility.Clear (bars (drawing P)) ∧ Represents (bars (drawing P)) P.g := by
  have same := represents P
  have deg := degree_preserved same cubic
  have sorted : Cubic (edges (drawing P)) := by
    intro v; exact (Nat.add_comm _ _).trans (deg v)
  exact ⟨clear _ (rows P) (no_crossings P ok) (has_incident _ sorted),same⟩

end MostLikelyDelaunay.PlaneLayoutGrid

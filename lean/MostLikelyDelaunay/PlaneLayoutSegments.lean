-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutOrder

namespace MostLikelyDelaunay.PlaneLayoutSegments

open PlaneLayoutOrder

structure Tracks (E : Type) where
  low : E → ℕ
  high : E → ℕ
  slope : E → ℚ
  intercept : E → ℚ
  rises : ∀ e, low e < high e

def x (T : Tracks E) (e : E) (y : ℚ) := T.intercept e + y*T.slope e
def active (T : Tracks E) (e : E) (y : ℚ) := (T.low e:ℚ) ≤ y ∧ y ≤ T.high e
def endpoint (T : Tracks E) (e : E) (y : ℚ) := y=(T.low e:ℚ) ∨ y=(T.high e:ℚ)

def Noncrossing (T : Tracks E) := ∀ a b, a≠b → ∀ y, active T a y → active T b y →
  x T a y=x T b y → endpoint T a y ∧ endpoint T b y

def side (T : Tracks E) (e : E) (r : ℕ) := if r=T.high e then -T.slope e else T.slope e

def leftAt (T : Tracks E) (a b : E) (r : ℕ) :=
  x T a r < x T b r ∨ (x T a r=x T b r ∧ side T a r < side T b r)

instance (T : Tracks E) (a b : E) (r : ℕ) : Decidable (leftAt T a b r) := by unfold leftAt; infer_instance

theorem left_trans (T : Tracks E) {a b c : E} {r} (h : leftAt T a b r) (j : leftAt T b c r) :
    leftAt T a c r := by
  rcases h with h|⟨h,k⟩ <;> rcases j with j|⟨j,l⟩
  · exact Or.inl (lt_trans h j)
  · exact Or.inl (h.trans_le j.le)
  · exact Or.inl (h.le.trans_lt j)
  · exact Or.inr ⟨h.trans j,lt_trans k l⟩

theorem left_asymmetric (T : Tracks E) {a b : E} {r} (h : leftAt T a b r) : ¬ leftAt T b a r := by
  intro j
  rcases left_trans T h j with no|⟨_,no⟩ <;> exact (lt_irrefl _ no)

private theorem no_reverse (T : Tracks E) (ok : Noncrossing T) {a b : E}
    {r s : ℚ} (hr : r<s) (ar : active T a r) (bs : active T b s)
    (br : active T b r) (as' : active T a s) (first : x T a r < x T b r) : x T a s ≤ x T b s := by
  by_contra! rev
  let d := T.slope a - T.slope b
  have slope : 0<d := by
    have eq : (x T a s-x T b s)-(x T a r-x T b r)=(s-r)*d := by dsimp [x,d]; ring
    have pos : 0<(s-r)*d := by linarith
    exact pos_of_mul_pos_right pos (sub_nonneg.mpr hr.le)
  let y := (T.intercept b - T.intercept a)/d
  have r' : r<y := by
    apply (lt_div_iff₀ slope).mpr; dsimp [x] at first; dsimp [d]; linarith
  have s' : y<s := by
    apply (div_lt_iff₀ slope).mpr; dsimp [x] at rev; dsimp [d]; linarith
  have same : x T a y=x T b y := by
    have zero : y*d = T.intercept b-T.intercept a := div_mul_cancel₀ _ slope.ne'
    dsimp [d] at zero; dsimp [x]; linarith
  have ne : a≠b := by intro eq; subst b; exact (lt_irrefl _ first)
  have hit := (ok a b ne y ⟨ar.1.trans r'.le,s'.le.trans as'.2⟩ ⟨br.1.trans r'.le,s'.le.trans bs.2⟩ same).1
  rcases hit with h|h <;> linarith [ar.1,as'.2]

theorem left_rises (T : Tracks E) (ok : Noncrossing T) {a b : E} {r s : ℕ}
    (rs : r≤s) (ar : active T a r) (as' : active T a s) (br : active T b r) (bs : active T b s)
    (old : leftAt T a b r) : leftAt T a b s := by
  rcases rs.eq_or_lt with rfl|h
  · exact old
  have lt : (r:ℚ)<s := by exact_mod_cast h
  have ne : a≠b := by intro p; subst b; exact left_asymmetric T old old
  rcases old with old|⟨same,k⟩
  · rcases (no_reverse T ok lt ar bs br as' old).lt_or_eq with done|same
    · exact Or.inl done
    obtain ⟨ea,eb⟩ := ok a b ne s as' bs same
    have upper (e : E) (r0 : active T e r) (e0 : endpoint T e s) : s=T.high e := by
      rcases e0 with h1|h1
      · exfalso; linarith [r0.1]
      · exact_mod_cast h1
    refine Or.inr ⟨same,?_⟩
    have eq : (x T a s-x T b s)-(x T a r-x T b r) = ((s:ℚ)-r)*(T.slope a-T.slope b) := by dsimp [x]; ring
    have pos : 0<((s:ℚ)-r)*(T.slope a-T.slope b) := by linarith
    have p := pos_of_mul_pos_right pos (sub_nonneg.mpr lt.le)
    simp only [side,ite_eq_left (upper a ar ea),ite_eq_left (upper b br eb)]
    linarith
  · have upper (e : E) (here : active T e s) : r≠T.high e := by
      intro eq
      have h1 : (r:ℚ)=T.high e := by exact_mod_cast eq
      linarith [here.2]
    simp only [side,ite_eq_right (upper a as'),ite_eq_right (upper b bs)] at k
    have p := mul_pos (sub_pos.mpr lt) (sub_pos.mpr k)
    apply Or.inl
    have eq : (x T b s-x T a s)-(x T b r-x T a r) = ((s:ℚ)-r)*(T.slope b-T.slope a) := by dsimp [x]; ring
    linarith

def before (T : Tracks E) (a b : E) :=
  let r := min (T.high a) (T.high b)
  decide (T.low a≤r ∧ T.low b≤r ∧ leftAt T a b r)

theorem before_iff (T : Tracks E) {a b} :
    before T a b=true ↔
    (let r := min (T.high a) (T.high b); T.low a≤r ∧ T.low b≤r ∧ leftAt T a b r) := by simp [before]

theorem compare_at (T : Tracks E) (ok : Noncrossing T) {a b : E} {r : ℕ}
    (ar : active T a r) (br : active T b r) (left : leftAt T a b r) : before T a b=true := by
  have ra : T.low a≤r := by exact_mod_cast ar.1
  have rb : T.low b≤r := by exact_mod_cast br.1
  have ha : r≤T.high a := by exact_mod_cast ar.2
  have hb : r≤T.high b := by exact_mod_cast br.2
  let s := min (T.high a) (T.high b)
  have rs : r≤s := le_min ha hb
  have va : T.low a≤s := ra.trans rs
  have vb : T.low b≤s := rb.trans rs
  have ah : s≤T.high a := min_le_left ..; have bh : s≤T.high b := min_le_right ..
  refine (before_iff T).mpr ⟨va,vb,left_rises T ok rs ar ⟨?_,?_⟩ br ⟨?_,?_⟩ left⟩
  all_goals exact_mod_cast ‹_›

theorem before_asym (T : Tracks E) (a b : E) (h : before T a b=true) : before T b a=false := by
  rw [Bool.eq_false_iff]
  intro bad
  have l := (before_iff T).mp h; have r := (before_iff T).mp bad
  dsimp only at l r; rw [min_comm] at r; exact left_asymmetric T l.2.2 r.2.2

theorem elimination (T : Tracks E) (ok : Noncrossing T) : Eliminates T.high (before T) := by
  intro e a b ea eb ae be
  obtain ⟨la,le',l⟩ := (before_iff T).mp ae
  obtain ⟨_,lb,r⟩ := (before_iff T).mp be
  simp only [min_eq_right ea,min_eq_left eb] at l r la lb
  apply compare_at T ok _ _ (left_trans T l r)
  · constructor <;> exact_mod_cast ‹_›
  · constructor <;> exact_mod_cast ‹_›

end MostLikelyDelaunay.PlaneLayoutSegments

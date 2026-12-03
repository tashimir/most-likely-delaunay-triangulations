-- Supports "Coordinates for the cycles and bridges" in the paper.
import Mathlib.Data.Int.Basic

namespace MostLikelyDelaunay.RouteGeometry

abbrev Lattice := ℤ × ℤ

structure Bar where
  left : ℤ
  right : ℤ
  level : ℤ
  deriving DecidableEq, Repr

structure Corridor where
  x : ℤ
  low : ℤ
  high : ℤ
  deriving DecidableEq, Repr

inductive Side
  | lower | upper
  deriving DecidableEq, Repr

def Gap (a b : ℤ) := a+100 ≤ b ∨ b+100 ≤ a

structure Chart (bars : List Bar) (edges : List Corridor) : Prop where
  height_gap : ∀ b ∈ bars, ∀ c ∈ bars, b.level ≠ c.level → Gap b.level c.level
  span : ∀ e∈edges, e.low+100≤e.high
  ends : ∀ e∈edges, (∃ b∈bars, b.level=e.low) ∧ ∃ b∈bars, b.level=e.high
  columns : ∀ e∈edges, ∀ f∈edges, e ≠ f → Gap e.x f.x
  visible : ∀ b∈bars, ∀ e∈edges, e.low<b.level → b.level<e.high →
    b.right+100≤e.x ∨ e.x+100≤b.left

def mid (e : Corridor) := (e.low+e.high)/2

def tip (e : Corridor) : Side → Lattice
  | .lower => (e.x,mid e)
  | .upper => (e.x,mid e+2)

def bridge (e : Corridor) : Lattice := (e.x,mid e+1)

def body (b : Bar) (p : Lattice) : Prop :=
  b.left-10≤p.1 ∧ p.1≤b.right+10 ∧ b.level-10≤p.2 ∧ p.2≤b.level+10

def arm (e : Corridor) : Side → Lattice → Prop
  | .lower, p => e.x-20≤p.1 ∧ p.1≤e.x ∧ e.low+10≤p.2 ∧ p.2≤mid e
  | .upper, p => e.x≤p.1 ∧ p.1≤e.x+20 ∧ mid e+2≤p.2 ∧ p.2≤e.high-10

def owner (e : Corridor) : Side → ℤ
  | .lower => e.low
  | .upper => e.high

def close (p q : Lattice) := p.1≤q.1+1 ∧ q.1≤p.1+1 ∧ p.2≤q.2+1 ∧ q.2≤p.2+1

def adjacent (p q : Lattice) :=
  (p.1=q.1 ∧ (p.2=q.2+1 ∨ q.2=p.2+1)) ∨ (p.2=q.2 ∧ (p.1=q.1+1 ∨ q.1=p.1+1))

theorem adjacent_close {p q : Lattice} (h : adjacent p q) : close p q := by
  unfold adjacent at h; unfold close; omega

theorem close_symm {p q : Lattice} (h : close p q) : close q p := by
  unfold close at *; omega

theorem close_refl (p : Lattice) : close p p := by unfold close; omega

variable {bs : List Bar} {es : List Corridor}

private theorem mid_range (e : Corridor) (span : e.low+100≤e.high) :
    e.low+50≤mid e ∧ mid e+50≤e.high := by
  unfold mid; omega

private theorem level_low (C : Chart bs es) {b e} (hb : b∈bs) (he : e∈es) :
    b.level=e.low ∨ Gap b.level e.low := by
  obtain ⟨v,hv,hl⟩ := (C.ends e he).1
  by_cases h : b.level=e.low
  · exact Or.inl h
  · exact Or.inr (hl ▸ C.height_gap b hb v hv (by rwa [hl]))

private theorem level_high (C : Chart bs es) {b e} (hb : b∈bs) (he : e∈es) :
    b.level=e.high ∨ Gap b.level e.high := by
  obtain ⟨v,hv,hl⟩ := (C.ends e he).2
  by_cases h : b.level=e.high
  · exact Or.inl h
  · exact Or.inr (hl ▸ C.height_gap b hb v hv (by rwa [hl]))

theorem body_body (C : Chart bs es) {b c p q} (hb : b∈bs) (hc : c∈bs)
    (diff : b.level≠c.level) (hp : body b p) (hq : body c q) : ¬close p q := by
  have gap := C.height_gap b hb c hc diff
  unfold body at hp hq; unfold Gap at gap; unfold close; omega

theorem body_arm (C : Chart bs es) {b e p q} (hb : b∈bs) (he : e∈es)
    (s : Side) (diff : b.level≠owner e s) (hp : body b p) (hq : arm e s q) : ¬close p q := by
  have lo := level_low C hb he
  have hi := level_high C hb he
  have hm := mid_range e (C.span e he)
  have vis := C.visible b hb e he
  unfold Gap at lo hi; unfold body at hp
  cases s <;> simp only [owner,arm] at diff hq <;> unfold close <;> omega

theorem arms_apart (C : Chart bs es) {e f p q} (he : e∈es) (hf : f∈es)
    (s t : Side) (diff : e≠f) (hp : arm e s p) (hq : arm f t q) : ¬close p q := by
  have gap := C.columns e he f hf diff
  unfold Gap at gap
  cases s <;> cases t <;> simp only [arm] at hp hq <;> unfold close <;> omega

theorem facing_apart {e p q} (hp : arm e .lower p) (hq : arm e .upper q) : ¬close p q := by
  unfold arm at hp hq; unfold close; omega

def solid (es : List Corridor) (b : Bar) (p : Lattice) : Prop :=
  body b p ∨ ∃ e∈es, ∃ s, owner e s=b.level ∧ arm e s p

theorem vertex_separation (C : Chart bs es) {b c p q} (hb : b∈bs) (hc : c∈bs)
    (diff : b.level≠c.level) (hp : solid es b p) (hq : solid es c q) : ¬close p q := by
  rcases hp with hp | ⟨e,he,s,own,hp⟩
  · rcases hq with hq | ⟨f,hf,t,own,hq⟩
    · exact body_body C hb hc diff hp hq
    · exact body_arm C hb hf t (own.symm ▸ diff) hp hq
  · rcases hq with hq | ⟨f,hf,t,own',hq⟩
    · exact fun h => body_arm C hc he s (own.symm ▸ Ne.symm diff) hq hp (close_symm h)
    · by_cases same : e=f
      · subst f
        cases s <;> cases t
        · exact False.elim (diff (own.symm.trans own'))
        · exact facing_apart hp hq
        · exact fun h => facing_apart hq hp (close_symm h)
        · exact False.elim (diff (own.symm.trans own'))
      · exact arms_apart C he hf s t same hp hq

theorem bridge_body (C : Chart bs es) {b e p} (hb : b∈bs) (he : e∈es)
    (hp : body b p) : ¬close (bridge e) p := by
  have hm := mid_range e (C.span e he)
  have vis := C.visible b hb e he
  simp only [bridge,close]
  unfold body at hp
  omega

theorem bridge_other_arm (C : Chart bs es) {e f p} (he : e∈es) (hf : f∈es)
    (s : Side) (diff : e≠f) (hp : arm f s p) : ¬close (bridge e) p := by
  have gap := C.columns e he f hf diff
  unfold Gap at gap
  cases s <;> simp only [arm] at hp <;> simp only [bridge,close] <;> omega

theorem bridges_apart (C : Chart bs es) {e f} (he : e∈es) (hf : f∈es)
    (diff : e≠f) : ¬close (bridge e) (bridge f) := by
  have gap := C.columns e he f hf diff
  unfold Gap at gap; simp only [bridge,close]; omega

theorem tip_in_arm (e : Corridor) (span : e.low+100≤e.high) (s : Side) :
    arm e s (tip e s) := by
  have := mid_range e span
  cases s <;> simp only [arm,tip] <;> omega

theorem bridge_arm {e p} (s : Side) (hp : arm e s p) :
    adjacent (bridge e) p ↔ p=tip e s := by
  cases s <;> simp only [arm] at hp <;> simp only [adjacent,bridge,tip,Prod.ext_iff] <;> omega

theorem bridge_off_solid (C : Chart bs es) {e b} (he : e∈es) (hb : b∈bs) :
    ¬solid es b (bridge e) := by
  rintro (h|⟨f,hf,s,_,h⟩)
  · exact bridge_body C hb he h (close_refl _)
  · by_cases same : e=f
    · subst f; cases s <;> simp only [arm,bridge] at h <;> omega
    · exact bridge_other_arm C he hf s same h (close_refl _)

theorem bridge_neighbours (C : Chart bs es) {e b p} (he : e∈es) (hb : b∈bs) :
    solid es b p ∧ adjacent (bridge e) p ↔ ∃ s, owner e s=b.level ∧ p=tip e s := by
  constructor
  · rintro ⟨hp,adj⟩
    rcases hp with body | ⟨f,hf,s,own,h⟩
    · exact False.elim (bridge_body C hb he body (adjacent_close adj))
    · by_cases same : e=f
      · subst f; exact ⟨s,own,(bridge_arm s h).mp adj⟩
      · exact False.elim (bridge_other_arm C he hf s same h (adjacent_close adj))
  · rintro ⟨s,own,rfl⟩
    have armSite := tip_in_arm e (C.span e he) s
    exact ⟨Or.inr ⟨e,he,s,own,armSite⟩,(bridge_arm s armSite).mpr rfl⟩

end MostLikelyDelaunay.RouteGeometry

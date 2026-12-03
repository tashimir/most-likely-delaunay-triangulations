-- Supports "Relative approximation and exact recovery of a unique modal triangulation" in the paper.
import MostLikelyDelaunay.QuantileSigns

namespace MostLikelyDelaunay.SlicePerm
open IncirclePolynomial QuantileSigns

def O {L : Type*} (p r : L→Point) (a b c : L) := sign (orient (p a) (p b) (p c))=sign (orient (r a) (r b) (r c))
def I {L : Type*} (p r : L→Point) (a b c d : L) := sign (incircle (p a) (p b) (p c) (p d))=sign (incircle (r a) (r b) (r c) (r d))

private theorem neg (x : ℝ) : sign (-x) = -sign x := by
  rcases lt_trichotomy x 0 with h|rfl|h <;> simp_all [sign, lt_asymm, ne_of_gt]

theorem O1 {L : Type*} (p r : L→Point) (a b c : L) : O p r a b c ↔ O p r b a c := by
  have swap (a b c : Point) : orient b a c = -orient a b c := by
    unfold orient
    ring
  simp only [O, swap (p a) (p b) (p c), swap (r a) (r b) (r c), neg, neg_inj]

theorem O2 {L : Type*} (p r : L→Point) (a b c : L) : O p r a b c ↔ O p r a c b := by
  have swap (a b c : Point) : orient a c b = -orient a b c := by
    unfold orient
    ring
  simp only [O, swap (p a) (p b) (p c), swap (r a) (r b) (r c), neg, neg_inj]

theorem Odup {L : Type*} (p r : L→Point) (a b c : L) (h : a=b ∨ a=c ∨ b=c) : O p r a b c := by
  obtain rfl|rfl|rfl := h
  all_goals
    unfold O
    exact (congrArg sign (show _ = (0:ℝ) by unfold orient;ring)).trans
      (congrArg sign (show _ = (0:ℝ) by unfold orient;ring)).symm

theorem I1 {L : Type*} (p r : L→Point) (a b c d : L) : I p r a b c d ↔ I p r b a c d := by
  have swap (a b c d : Point) : incircle b a c d = -incircle a b c d := by
    unfold incircle orient
    ring
  simp only [I, swap (p a) (p b) (p c) (p d), swap (r a) (r b) (r c) (r d), neg, neg_inj]

theorem I2 {L : Type*} (p r : L→Point) (a b c d : L) : I p r a b c d ↔ I p r a c b d := by
  have swap (a b c d : Point) : incircle a c b d = -incircle a b c d := by
    unfold incircle orient
    ring
  simp only [I, swap (p a) (p b) (p c) (p d), swap (r a) (r b) (r c) (r d), neg, neg_inj]

theorem I3 {L : Type*} (p r : L→Point) (a b c d : L) : I p r a b c d ↔ I p r a b d c := by
  have swap (a b c d : Point) : incircle a b d c = -incircle a b c d := by
    unfold incircle orient
    ring
  simp only [I, swap (p a) (p b) (p c) (p d), swap (r a) (r b) (r c) (r d), neg, neg_inj]

theorem Idup {L : Type*} (p r : L→Point) (a b c d : L) (h : a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d) : I p r a b c d := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl := h
  all_goals
    unfold I
    exact (congrArg sign (show _ = (0:ℝ) by unfold incircle orient;ring)).trans
      (congrArg sign (show _ = (0:ℝ) by unfold incircle orient;ring)).symm

theorem pair_cases {L : Type*} [DecidableEq L] {a b x y : L} (ab : a≠b)
    (h : ({a,b} : Finset L) = {x,y}) : (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have mem (v : L) (hv : v∈({a,b} : Finset L)) : v=x ∨ v=y := by simpa [h] using hv
  have := mem a (by simp)
  have := mem b (by simp)
  grind

theorem triple_cases {L : Type*} [DecidableEq L] {a b c x y z : L} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (h : ({a,b,c} : Finset L) = {x,y,z}) :
    (a=x ∧ b=y ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨ (a=y ∧ b=x ∧ c=z) ∨
    (a=y ∧ b=z ∧ c=x) ∨ (a=z ∧ b=x ∧ c=y) ∨ (a=z ∧ b=y ∧ c=x) := by
  have mem (v : L) (hv : v∈({a,b,c} : Finset L)) : v=x ∨ v=y ∨ v=z := by simpa [h] using hv
  have := mem a (by simp)
  have := mem b (by simp)
  have := mem c (by simp)
  grind

end MostLikelyDelaunay.SlicePerm

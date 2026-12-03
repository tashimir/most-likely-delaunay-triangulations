-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.RationalMachine
import MostLikelyDelaunay.ExtractFaces

namespace MostLikelyDelaunay.FaceGeometry
open LayoutCode LayoutLists BoxLists ExtractFaces
open RationalMachine (leQ ltQ)
open GridCurves (Point)

abbrev Triple := ℕ × ℕ × ℕ
abbrev Sites := List Point
abbrev Ctx := Sites × Triple
abbrev With := Ctx × ℕ
variable {α : Type} [Rep α]

def orient (a b c : Op α Point) : Op α ℚ :=
  let dif:= @RationalMachine.sub α _
  let mul:= @RationalMachine.mul α _
  dif (mul (dif b.L a.L) (dif c.R a.R)) (mul (dif b.R a.R) (dif c.L a.L))

def sq (a : Op α Point) : Op α ℚ :=
  RationalMachine.add (RationalMachine.mul a.L a.L) (RationalMachine.mul a.R a.R)

def circle (a b c j : Op α Point) : Op α ℚ :=
  let mk (u v w x : Op α Point):=RationalMachine.mul (sq u) (orient v w x)
  RationalMachine.sub (RationalMachine.add
    (RationalMachine.sub (mk a b c j) (mk b a c j)) (mk c a b j)) (mk j a b c)

theorem orient_val (a b c : Op α Point) (k : α) :
    (orient a b c).val k=GridCurves.orient (a.val k) (b.val k) (c.val k) := rfl

theorem circle_val (a b c j : Op α Point) (k : α) :
    (circle a b c j).val k=GridCurves.incircle (a.val k) (b.val k) (c.val k) (j.val k) := by
  change (_*_+_*_)*_-(_*_+_*_)*_+(_*_+_*_)*_-(_*_+_*_)*_=_
  simp [GridCurves.incircle,GridCurves.normSq,pow_two]
  rfl

def point (sites : Op α Sites) (idx : Op α ℕ) : Op α Point :=
  (idx.pair sites).comp (nthD (0,0))

theorem point_val (sites : Op α Sites) (idx : Op α ℕ) (z : α) :
    (point sites idx).val z=(sites.val z)[idx.val z]?.getD (0,0) := by
  change ((sites.val z).drop (idx.val z)).headD _=_
  simp [List.headD_eq_head?_getD]

def get (xs : Sites) (i : ℕ) := xs[i]?.getD (0,0)

def A : Op Ctx ℚ := orient (point fst snd.L) (point fst snd.R.L) (point fst snd.R.R)
def I : Op With ℚ := circle (point fst.L fst.R.L) (point fst.L fst.R.R.L)
  (point fst.L fst.R.R.R) (point fst.L snd)

theorem area_val (xs : Sites) (t : Triple) :
    A.val (xs,t)=GridCurves.orient (get xs t.1) (get xs t.2.1) (get xs t.2.2) := by
  simp only [A,orient_val,point_val];rfl

theorem test_val (xs : Sites) (t : Triple) (j : ℕ) :
    I.val ((xs,t),j)=GridCurves.incircle (get xs t.1) (get xs t.2.1) (get xs t.2.2) (get xs j) := by
  simp only [I,circle_val,point_val];rfl

def neqN (a b : Op α ℕ) := Op.test injectNat a b (konst false) (konst true)
theorem neqN_val (a b : Op α ℕ) (z : α) : (neqN a b).val z=decide (a.val z≠b.val z) := by
  by_cases h:a.val z=b.val z <;> simp [neqN,Op.test,h,konst]
def ltN (a b : Op α ℕ) := CellFresh.notOp ((b.pair a).comp le)
theorem ltN_val (a b : Op α ℕ) (z : α) : (ltN a b).val z=decide (a.val z<b.val z) := by
  change (if decide (b.val z≤a.val z) then false else true)=_
  by_cases h:b.val z≤a.val z <;> simp [h,lt_of_not_ge,not_lt_of_ge]

def diff3 : Op Triple Bool := boolAnd (neqN fst snd.L) (boolAnd (neqN fst snd.R) (neqN snd.L snd.R))
def ordered : Op Triple Bool := boolAnd (ltN fst snd.L) (ltN snd.L snd.R)
def diff4 : Op (Triple×ℕ) Bool := boolAnd (neqN fst.L snd)
  (boolAnd (neqN fst.R.L snd) (neqN fst.R.R snd))
def nz (x : Op α ℚ) : Op α Bool :=
  BinaryOps.branch (ltQ x (konst 0)) (konst true) (ltQ (konst 0) x)
theorem nz_val (x : Op α ℚ) (z : α) : (nz x).val z=decide (x.val z≠0) := by
  change (if decide (x.val z<0) then true else decide (0<x.val z))=_
  rcases lt_trichotomy (x.val z) 0 with h|h|h
  · simp [h,h.ne]
  · simp [h]
  · simp [h,h.ne',not_lt_of_ge h.le]

def outside : Op With Bool := leQ (RationalMachine.mul (fst.comp A) I) (konst 0)

end MostLikelyDelaunay.FaceGeometry

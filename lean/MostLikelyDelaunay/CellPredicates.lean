-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.SiteFractions
import MostLikelyDelaunay.LayoutLists
import MostLikelyDelaunay.RationalGridInsertion

namespace MostLikelyDelaunay.CellPredicates
open LayoutCode LayoutLists SiteFractions GridCurves

abbrev Quad := XY×XY×XY×XY
inductive Role | first | second | third | last

def pick : Role→Op Quad XY
  | .first=>fst
  | .second=>snd.L
  | .third=>snd.R.L
  | .last=>snd.R.R

def Valid (q : Quad) := good q.1 ∧ good q.2.1 ∧ good q.2.2.1 ∧ good q.2.2.2
private theorem pick_ok (q : Quad) (h : Valid q) (r : Role) : good ((pick r).val q) := by
  cases r
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

inductive E
  | x (r : Role)
  | y (r : Role)
  | minus (a b : E)
  | plus (a b : E)
  | prod (a b : E)

def E.program : E→Op Quad Frac
  | .x i=>(pick i).L
  | .y i=>(pick i).R
  | .minus a b=>addF native a.program (negF b.program)
  | .plus a b=>addF native a.program b.program
  | .prod a b=>mulF native a.program b.program

def E.value : E→Quad→ℚ
  | .x i,q=>(xy ((pick i).val q)).1
  | .y i,q=>(xy ((pick i).val q)).2
  | .minus a b,q=>a.value q-b.value q
  | .plus a b,q=>a.value q+b.value q
  | .prod a b,q=>a.value q*b.value q

theorem eval (e : E) (q : Quad) (h : Valid q) :
    proper (e.program.val q) ∧ val (e.program.val q)=e.value q := by
  induction e with
  | x r=>exact ⟨(pick_ok q h r).1,rfl⟩
  | y r=>exact ⟨(pick_ok q h r).2,rfl⟩
  | minus a b ha hb=>
    refine ⟨(add_ok ..).2 ⟨ha.1,hb.1⟩,?_⟩
    rw [E.program,add_val _ _ _ _ ha.1 ((neg_ok ..).2 hb.1),neg_val,ha.2,hb.2,E.value,sub_eq_add_neg]
  | plus a b ha hb=>
    exact ⟨(add_ok ..).2 ⟨ha.1,hb.1⟩,by rw [E.program,add_val _ _ _ _ ha.1 hb.1,ha.2,hb.2];rfl⟩
  | prod a b ha hb=>
    exact ⟨(mul_ok ..).2 ⟨ha.1,hb.1⟩,by rw [E.program,mul_val,ha.2,hb.2];rfl⟩

def area (a b c : Role) : E :=
  .minus (.prod (.minus (.x b) (.x a)) (.minus (.y c) (.y a)))
    (.prod (.minus (.y b) (.y a)) (.minus (.x c) (.x a)))
def square (a : Role) : E := .plus (.prod (.x a) (.x a)) (.prod (.y a) (.y a))
def circle : E := .minus (.plus (.minus (.prod (square .first) (area .second .third .last))
    (.prod (square .second) (area .first .third .last))) (.prod (square .third) (area .first .second .last)))
    (.prod (square .last) (area .first .second .third))

def zero (e : E) := eqF native e.program (konst (whole 0 0))

theorem zero_ok (e : E) (q : Quad) (h : Valid q) :
    (zero e).val q=decide (e.value q=0) := by
  rw [zero,eq_val _ _ _ _ (eval e q h).1 (whole_ok 0 0),(eval e q h).2]
  simp [konst]

theorem area_zero (a b c : Role) (q : Quad) (h : Valid q) :
    (zero (area a b c)).val q=decide (orient (xy ((pick a).val q)) (xy ((pick b).val q))
      (xy ((pick c).val q))=0) := zero_ok _ q h

theorem circle_zero (a b c x : XY) (h : Valid (a,b,c,x)) :
    (zero circle).val (a,b,c,x)=decide (incircle (xy a) (xy b) (xy c) (xy x)=0) := by
  rw [zero_ok _ _ h]
  simp only [circle,square,area,E.value,pick,Op.comp,fst,snd,incircle,normSq,orient,pow_two]

end MostLikelyDelaunay.CellPredicates

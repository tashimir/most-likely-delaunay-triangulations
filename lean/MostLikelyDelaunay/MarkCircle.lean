-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.BinaryDivision
import MostLikelyDelaunay.CellPredicates
import MostLikelyDelaunay.FaceCatalogue

namespace MostLikelyDelaunay.MarkCircle
open LayoutCode LayoutLists BinaryOps BinaryDivision
open SiteFractions CellPredicates

def inverse : Op Frac Frac :=
  let neg:=((konst (N.mk 0)).pair snd).pair ((fst.R.pair fst.L).comp difference)
  let pos:=(snd.pair (konst (N.mk 0))).pair (fst.comp difference)
  Op.test injectN fst.L fst.R (konst (whole 0 0)) (choose (fst.comp leOp) neg pos)

theorem inverse_val (x : Frac) (hx:proper x) : proper (inverse.val x) ∧ val (inverse.val x)=(val x)⁻¹ := by
  obtain ⟨⟨⟨a⟩,⟨b⟩⟩,⟨d⟩⟩:=x
  change d≠0 at hx
  have nz : (d:ℚ)≠0:=by exact_mod_cast hx
  rcases lt_trichotomy a b with h|h|h
  · have e : N.mk a ≠ N.mk b:=fun eq=>(ne_of_lt h) (congrArg N.n eq)
    simp only [inverse,Op.test,Op.comp,Op.pair,fst,snd,konst,choose,leOp,e,ite_false,decide_eq_true_eq,
      Nat.le_of_lt h,ite_true,difference,proper,val,Nat.cast_zero,zero_sub,Nat.cast_sub (Nat.le_of_lt h)]
    have s : (a:ℚ)<b:=by exact_mod_cast h
    constructor
    · omega
    · field_simp
      rw [show ((a:ℚ)-b) = -(b-a) by ring, div_neg]
  · subst b
    simp [inverse,Op.test,Op.comp,Op.pair,fst,snd,konst,whole,val,proper]
  · have e : N.mk a ≠ N.mk b:=fun eq=>(ne_of_gt h) (congrArg N.n eq)
    simp only [inverse,Op.test,Op.comp,Op.pair,fst,snd,konst,choose,leOp,e,ite_false,decide_eq_true_eq,
      not_le_of_gt h,difference,proper,val,Nat.cast_zero,sub_zero,Nat.cast_sub (Nat.le_of_lt h)]
    have s : (b:ℚ)<a:=by exact_mod_cast h
    constructor
    · omega
    · field_simp

def divide [Rep α] (a b : Op α Frac) : Op α Frac := mulF native a (b.comp inverse)

theorem division [Rep α] (a b : Op α Frac) (z : α) (ha : proper (a.val z)) (hb : proper (b.val z)) :
    proper ((divide a b).val z) ∧ val ((divide a b).val z)=val (a.val z)/val (b.val z) := by
  obtain ⟨hi,eq⟩:=inverse_val (b.val z) hb
  refine ⟨(mul_ok ..).2 ⟨ha,hi⟩,?_⟩
  rw [divide,mul_val];change _*val (inverse.val (b.val z))=_
  rw [eq,div_eq_mul_inv]

private def lhs : E := .minus (square .second) (square .first)
private def rhs : E := .minus (square .third) (square .first)
private def det : E := .plus (area .first .second .third) (area .first .second .third)
private def cx : E := .minus (.prod lhs (.minus (.y .third) (.y .first)))
    (.prod rhs (.minus (.y .second) (.y .first)))
private def cy : E := .minus (.prod (.minus (.x .second) (.x .first)) rhs)
    (.prod (.minus (.x .third) (.x .first)) lhs)

def centre : Op Quad XY := (divide cx.program det.program).pair (divide cy.program det.program)

theorem center_val (q : Quad) (h : Valid q) :
    good (centre.val q) ∧ xy (centre.val q)=FaceCatalogue.circumcentre (xy q.1) (xy q.2.1) (xy q.2.2.1) := by
  obtain ⟨hd,ed⟩:=eval det q h
  obtain ⟨hx,ex⟩:=eval cx q h
  obtain ⟨hy,ey⟩:=eval cy q h
  obtain ⟨x,vx⟩:=division cx.program det.program q hx hd
  obtain ⟨y,vy⟩:=division cy.program det.program q hy hd
  refine ⟨⟨x,y⟩,Prod.ext ?_ ?_⟩
  · change val ((divide cx.program det.program).val q)=_
    rw [vx,ex,ed]
    simp only [cx,lhs,rhs,det,E.value,square,area,pick,LayoutCode.fst,LayoutCode.snd,Op.comp,
      FaceCatalogue.circumcentre,GridCurves.normSq,GridCurves.orient,pow_two,two_mul]
  · change val ((divide cy.program det.program).val q)=_
    rw [vy,ey,ed]
    simp only [cy,lhs,rhs,det,E.value,square,area,pick,LayoutCode.fst,LayoutCode.snd,Op.comp,
      FaceCatalogue.circumcentre,GridCurves.normSq,GridCurves.orient,pow_two,two_mul]

def squared : Op (XY × XY) Frac :=
  let dx:=addF native snd.L (negF fst.L)
  let dy:=addF native snd.R (negF fst.R)
  addF native (mulF native dx dx) (mulF native dy dy)

theorem squared_val (c p : XY) (hc : good c) (hp : good p) :
    proper (squared.val (c,p)) ∧ val (squared.val (c,p))=RationalClearance.distSq (xy c) (xy p) := by
  have hx := (add_ok native snd.L (negF fst.L) (c,p)).2 ⟨hp.1,hc.1⟩
  have hy := (add_ok native snd.R (negF fst.R) (c,p)).2 ⟨hp.2,hc.2⟩
  unfold squared
  constructor
  · exact (add_ok ..).2 ⟨(mul_ok ..).2 ⟨hx,hx⟩,(mul_ok ..).2 ⟨hy,hy⟩⟩
  · rw [add_val _ _ _ _ ((mul_ok ..).2 ⟨hx,hx⟩) ((mul_ok ..).2 ⟨hy,hy⟩),mul_val,mul_val,
      add_val _ _ _ _ hp.1 ((neg_ok ..).2 hc.1),add_val _ _ _ _ hp.2 ((neg_ok ..).2 hc.2),neg_val,neg_val]
    simp only [Op.comp,fst,snd,RationalClearance.distSq,xy,pow_two,sub_eq_add_neg]

def circleData : Op Quad (XY×Frac) := centre.pair ((centre.pair fst).comp squared)

theorem circle_val (q : Quad) (h : Valid q) :
    good (circleData.val q).1 ∧ proper (circleData.val q).2 ∧
      (xy (circleData.val q).1,val (circleData.val q).2)=FaceCatalogue.circle (xy q.1) (xy q.2.1) (xy q.2.2.1) := by
  obtain ⟨ok,eq⟩:=center_val q h
  obtain ⟨hk,ek⟩:=squared_val (centre.val q) q.1 ok h.1
  exact ⟨ok,hk,Prod.ext eq (ek.trans (congrArg (fun c=>RationalClearance.distSq c (xy q.1)) eq))⟩

end MostLikelyDelaunay.MarkCircle

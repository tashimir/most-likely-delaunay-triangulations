-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.SiteFractions
import MostLikelyDelaunay.Marks

namespace MostLikelyDelaunay.SiteLocal
open WordMachine LayoutCode BinaryOps SiteFractions CellRealization
open Marks (Tagged ZGrid)

abbrev Ratio := N × N
def ratio (a : Ratio) : ℚ := (a.1.n:ℚ)/a.2.n

def selector {α β : Type} [Rep α] [Rep β] (d : Op α Dir) (f : Dir→Op α β) : Op α β :=
  Op.test Marks.dir_injective d (konst Dir.east) (f .east)
    (Op.test Marks.dir_injective d (konst Dir.north) (f .north)
    (Op.test Marks.dir_injective d (konst Dir.west) (f .west) (f .south)))

theorem selector_val {α β : Type} [Rep α] [Rep β] (d : Op α Dir) (f : Dir→Op α β) (a : α) :
    (selector d f).val a=(f (d.val a)).val a := by
  cases h:d.val a <;> simp [selector,Op.test,konst,h]

theorem shape_injective : Function.Injective (@enc Shape _) := by
  rintro i j h
  cases i <;> cases j <;> first | rfl | exact False.elim ((by decide : ¬ _ ) h)

def byShape {α β : Type} [Rep α] [Rep β] (s : Op α Shape) (f : Shape→Op α β) : Op α β :=
  Op.test shape_injective s (konst Shape.cornerUp) (f .cornerUp)
    (Op.test shape_injective s (konst Shape.cornerDown) (f .cornerDown)
    (Op.test shape_injective s (konst Shape.straightUp) (f .straightUp) (f .straightDown)))

theorem shape_val {α β : Type} [Rep α] [Rep β] (s : Op α Shape) (f : Shape→Op α β) (a : α) :
    (byShape s f).val a=(f (s.val a)).val a := by
  cases h:s.val a <;> simp [byShape,Op.test,konst,h]

variable {α : Type} [Rep α]

def normed (d : Dir) : XY :=
  match d with
  | .east => (whole 1 0,whole 0 0)
  | .west => (whole 0 1,whole 0 0)
  | .north => (whole 0 0,whole 1 0)
  | .south => (whole 0 0,whole 0 1)

theorem unit_ok (d : Dir) : good (normed d) ∧ xy (normed d)=unit d := by
  cases d <;> norm_num [good,proper,xy,normed,unit,whole,val]

def rotateXY (d : Op α Dir) (p : Op α XY) : Op α XY := selector d fun
  | .east => p
  | .north => (negF p.R).pair p.L
  | .west => (negF p.L).pair (negF p.R)
  | .south => p.R.pair (negF p.L)

theorem rotation (d : Op α Dir) (p : Op α XY) (a : α) (hp : good (p.val a)) :
    good ((rotateXY d p).val a) ∧ xy ((rotateXY d p).val a)=rotate (d.val a) (xy (p.val a)) := by
  rw [rotateXY,selector_val]
  cases d.val a <;> simp_all [good,proper,xy,rotate,Op.pair,Op.comp,negF,fst,snd,val] <;> ring_nf
  trivial

def roundPoint (M : Arithmetic) (t : Op α Ratio) : Op α XY :=
  let u := t.L
  let v := t.R
  let u2 := mnum M u u
  let v2 := mnum M v v
  let den := anum v2 u2
  let uv := mnum M u v
  ((v2.pair u2).pair den).pair (((anum uv uv).pair (konst (N.mk 0))).pair den)

theorem round_val (M : Arithmetic) (t : Op α Ratio) (a : α) (hv : (t.val a).2.n ≠ 0) :
    good ((roundPoint M t).val a) ∧ xy ((roundPoint M t).val a)=fourth .straightUp (ratio (t.val a)) := by
  let u:=(t.val a).1.n
  let v:=(t.val a).2.n
  have v0 : (v:ℚ) ≠ 0 := by exact_mod_cast hv
  have pos : 0<v*v+u*u := by positivity
  have posq : 0<(v:ℚ)*v+(u:ℚ)*u := by exact_mod_cast pos
  simp only [roundPoint,good,proper,xy,val,Op.comp,Op.pair,fst,snd,mnum,anum,plus,M.correct,konst,
    ratio,fourth,sign,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,sub_zero,one_mul]
  change ((v*v+u*u ≠ 0) ∧ (v*v+u*u ≠ 0)) ∧ _
  refine ⟨⟨by omega,by omega⟩,?_⟩
  change (((v:ℚ)*v-u*u)/(v*v+u*u),((u:ℚ)*v+u*v)/(v*v+u*u))=
    ((1-((u:ℚ)/v)^2)/(1+((u:ℚ)/v)^2),2*((u:ℚ)/v)/(1+((u:ℚ)/v)^2))
  apply Prod.ext <;> dsimp only
  all_goals field_simp <;> ring

def signedRay (M : Arithmetic) (s : Op α Shape) (t : Op α Ratio) : Op α XY :=
  let p := roundPoint M t
  let flip := p.L.pair (negF p.R)
  byShape s fun
    | .cornerUp | .straightUp => p
    | .cornerDown | .straightDown => flip

theorem ray_val (M : Arithmetic) (s : Op α Shape) (t : Op α Ratio) (a : α)
    (hv : (t.val a).2.n ≠ 0) :
    good ((signedRay M s t).val a) ∧ xy ((signedRay M s t).val a)=fourth (s.val a) (ratio (t.val a)) := by
  have h:=round_val M t a hv
  obtain ⟨hok,he⟩:=h
  have hx:=congrArg Prod.fst he
  have hy:=congrArg Prod.snd he
  rw [signedRay,shape_val]
  cases s.val a <;> first | exact ⟨hok,he⟩ | skip
  all_goals refine ⟨⟨hok.1,hok.2⟩,Prod.ext hx ?_⟩
  all_goals
    change val ((negF (roundPoint M t).R).val a)=_
    rw [neg_val]
    change -val ((roundPoint M t).val a).2=_
    change val ((roundPoint M t).val a).2=_ at hy
    rw [hy]
    simp [fourth,sign,neg_div]

end MostLikelyDelaunay.SiteLocal

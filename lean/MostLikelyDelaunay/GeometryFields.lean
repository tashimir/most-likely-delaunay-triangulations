-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.GeometryRays

namespace MostLikelyDelaunay.GeometryFields

open OrthogonalVisibility Probability GeometryLabels GeometryRays CellRealization
open GeometryArea GeometryLinear IncirclePolynomial
open scoped InnerProductSpace

def amount {D : Bars n m} (H : GridCellContactModel.Contacts D) (field : ℚ) : Slots D→ℚ
  | .inr (.inl q) => if q.2=marked D H q.1 then field else 0
  | _ => 0

def rayQ (c : Cell) (i : Fin 4) : GridCurves.Point := site c i - centre c.pos

def offset {D : Bars n m} (H : GridCellContactModel.Contacts D) (t u field : ℚ) (a : Slots D) :
    GridCurves.Point := amount H field a • rayQ (actualCell D t u (owner D a).1) (owner D a).2

def complexOf (p : GridCurves.Point) : ℂ := ⟨p.1,p.2⟩

theorem offset_eq {D : Bars n m} (H : GridCellContactModel.Contacts D) (t u field : ℚ) (a : Slots D) :
    complexOf (offset H t u field a) = ((amount H field a):ℝ) • directionAt D t u a := by
  apply Complex.ext <;> simp [complexOf,offset,rayQ,directionAt,point,smul_eq_mul]

def globalOffset {D : Bars n m} (H : GridCellContactModel.Contacts D) {B I : Type*}
    [Fintype B] [DecidableEq I] (t u field : B→ℚ) (lab : B→Slots D→I) (i : I) : GridCurves.Point :=
  ∑ a : B × Slots D, if lab a.1 a.2=i then offset H (t a.1) (u a.1) (field a.1) a.2 else 0

theorem on_label {D : Bars n m} (H : GridCellContactModel.Contacts D) {B I : Type*}
    [Fintype B] [DecidableEq I] (t u field : B→ℚ) (lab : B→Slots D→I)
    (inj : Function.Injective (fun p : Σ _ : B,Slots D => lab p.1 p.2)) (b : B) (a : Slots D) :
    globalOffset H t u field lab (lab b a)=offset H (t b) (u b) (field b) a := by
  classical
  have single (p : B × Slots D) : lab p.1 p.2=lab b a ↔ p=(b,a) := by
    rcases p with ⟨i,v⟩
    constructor
    · intro eq;have same : (⟨i,v⟩ : Σ _ : B,Slots D)=⟨b,a⟩:=inj eq;cases same;rfl
    · intro eq;exact congrArg (fun p : B × Slots D => lab p.1 p.2) eq
  simp [globalOffset,single]

noncomputable def vel (x y : ℂ) : IncirclePolynomial.Point := ((x+y).re,(x+y).im)

theorem projected {D : Bars n m} (H : GridCellContactModel.Contacts D) (t u field : ℚ)
    (a : Cells D) (i : Fin 4) (x : ℂ) (r : ℕ) (b : Fin k) :
    let c:=GeometryAssembly.moveCell r b (actualCell D t u a)
    let s:=slot H a i
    let v:=vel x (complexOf (offset H t u field s))
    dot (reference c i) (rotateReal (back c.dir) v) =
      (if reversed a i then -1 else 1)*
        (inner ℝ (directionAt D t u s) x + ((amount H field s):ℝ)) := by
  intro c s v
  let d:=directionAt D t u s
  have d1 : inner ℝ d d=1 := by rw [real_inner_self_eq_norm_sq,direction_unit];norm_num
  have radial:=with_noise c i (x+complexOf (offset H t u field s))
  change dot (reference c i) (rotateReal (back c.dir) v)=_ at radial
  rw [radial,show ray c i=ray (actualCell D t u a) i from shifted ..,direction D H t u a i,offset_eq]
  change inner ℝ (if reversed a i then -d else d) (x+((amount H field s):ℝ) • d)=_
  change inner ℝ (if reversed a i then -d else d) (x+((amount H field s):ℝ) • d)= (if reversed a i then -1 else 1)*(inner ℝ d x+((amount H field s):ℝ))
  cases reversed a i <;> simp only [Bool.false_eq_true,ite_false,ite_true,inner_neg_left,inner_add_right,real_inner_smul_right,d1,mul_one,one_mul,neg_one_mul]
  ring

end MostLikelyDelaunay.GeometryFields

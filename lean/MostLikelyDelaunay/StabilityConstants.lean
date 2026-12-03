-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.PlacementStability

namespace MostLikelyDelaunay.StabilityConstants
open RationalClearanceBits StabilityBounds StabilityPrecision IncircleStability
open CellRealization GeometryArea GeometryLabels

def rStar (B : ℕ) : ℚ := 1/2^certBits B

def constP (B : ℕ) : ℚ := 2^certBits B

def scale (B R T : ℕ) : ℚ := dyadic B (R+2) T

theorem range (B : ℕ) : 0<rStar B ∧ rStar B≤1 ∧ 1≤constP B :=
  ⟨by unfold rStar; positivity, (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)),
    one_le_pow₀ (by norm_num)⟩

theorem sizes (B : ℕ) : 1/rStar B=2^(100*(B+1)) ∧ constP B=2^(100*(B+1)) ∧
    Real.log (1/(rStar B:ℝ))+Real.log (constP B:ℝ)=200*((B:ℝ)+1)*Real.log 2 := by
  refine ⟨by simp [rStar,certBits],rfl,?_⟩
  have e : 1/(rStar B:ℝ)=(2:ℝ)^(100*(B+1)) := by simp [rStar,certBits]
  have f : (constP B:ℝ)=(2:ℝ)^(100*(B+1)) := by simp [constP,certBits]
  rw [e,f,Real.log_pow]
  push_cast
  ring

theorem scale_eq (B R T : ℕ) : scale B R T=1/2^exponent B (R+2) T := rfl

theorem large (B : ℕ) : (160:ℚ)≤constP B :=
  (by norm_num : (160:ℚ)≤2^8).trans (pow_le_pow_right₀ (by norm_num) (by simp only [certBits]; omega))

theorem away {x : ℚ} {K : ℕ} (h : bounded x K) (nz : x≠0) : 1/(2:ℚ)^K≤|x| := by
  have hd : (x.den:ℚ)≤2^K := by exact_mod_cast (max_le_iff.mp h).2
  have hn : (1:ℚ)≤|(x.num:ℚ)| := by exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr nz)
  have pd : (0:ℚ)<x.den := by exact_mod_cast x.pos
  calc 1/(2:ℚ)^K ≤ 1/(x.den:ℚ) := one_div_le_one_div_of_le pd hd
    _ ≤ |(x.num:ℚ)|/x.den := div_le_div_of_nonneg_right hn pd.le
    _ = |x| := by rw [←abs_of_pos pd,←abs_div,Rat.num_div_den]

theorem orient_width {a b c : GridCurves.Point} {B : ℕ} (ha : pointBound a B)
    (hb : pointBound b B) (hc : pointBound c B) : bounded (GridCurves.orient a b c) (8*B+5) :=
  CompletionBudget.bounded_mono (minus (times_bound (minus hb.1 ha.1) (minus hc.2 ha.2))
    (times_bound (minus hb.2 ha.2) (minus hc.1 ha.1))) (by omega)

private theorem norm_width {a : GridCurves.Point} {B : ℕ} (ha : pointBound a B) :
    bounded (GridCurves.normSq a) (4*B+1) := by
  have h:=plus (times_bound ha.1 ha.1) (times_bound ha.2 ha.2)
  unfold GridCurves.normSq
  rw [pow_two,pow_two]
  exact CompletionBudget.bounded_mono h (by omega)

theorem incircle_width {a b c d : GridCurves.Point} {B : ℕ} (ha : pointBound a B)
    (hb : pointBound b B) (hc : pointBound c B) (hd : pointBound d B) :
    bounded (GridCurves.incircle a b c d) (48*B+27) :=
  CompletionBudget.bounded_mono (minus (plus (minus (times_bound (norm_width ha) (orient_width hb hc hd))
    (times_bound (norm_width hb) (orient_width ha hc hd))) (times_bound (norm_width hc) (orient_width ha hb hd)))
    (times_bound (norm_width hd) (orient_width ha hb hc))) (by omega)

theorem orient_lower {a b c : GridCurves.Point} {B : ℕ} (ha : pointBound a B) (hb : pointBound b B)
    (hc : pointBound c B) (nz : GridCurves.orient a b c≠0) : rStar B≤|GridCurves.orient a b c| :=
  away (CompletionBudget.bounded_mono (orient_width ha hb hc) (by simp only [certBits]; omega)) nz

theorem incircle_lower {a b c d : GridCurves.Point} {B : ℕ} (ha : pointBound a B)
    (hb : pointBound b B) (hc : pointBound c B) (hd : pointBound d B)
    (nz : GridCurves.incircle a b c d≠0) : rStar B≤|GridCurves.incircle a b c d| :=
  away (CompletionBudget.bounded_mono (incircle_width ha hb hc hd) (by simp only [certBits]; omega)) nz

private theorem abs_cast {x : ℚ} {B : ℕ} (h : bounded x B) : |(x:ℝ)|≤(2:ℝ)^B := by
  have t : |x|≤(2:ℚ)^B := (RationalClearance.magnitude x).trans (by exact_mod_cast h)
  exact_mod_cast t

private structure Delta (a b H δ : ℝ) : Prop where
  left : |a|≤H
  right : |b|≤H
  error : |b-a|≤H*δ

private theorem grow {A B : ℝ} (a : 1≤A) (b : 1≤B) : A+B ≤ 2*(A*B) := by
  nlinarith only [mul_le_mul_of_nonneg_left a (by linarith : 0≤B),
    mul_le_mul_of_nonneg_left b (by linarith : 0≤A)]

private theorem combine {a b c d A B δ : ℝ} (p : Delta a b A δ) (q : Delta c d B δ)
    (hA : 1≤A) (hB : 1≤B) (hδ : 0≤δ) :
    Delta (a+c) (b+d) (2*(A*B)) δ ∧ Delta (a-c) (b-d) (2*(A*B)) δ := by
  have h := grow hA hB
  have err := (add_le_add p.error q.error).trans ((add_mul A B δ).symm.le.trans (mul_le_mul_of_nonneg_right h hδ))
  refine ⟨⟨(abs_add_le ..).trans ((add_le_add p.left q.left).trans h),
    (abs_add_le ..).trans ((add_le_add p.right q.right).trans h),?_⟩,
    ⟨(abs_sub ..).trans ((add_le_add p.left q.left).trans h),
    (abs_sub ..).trans ((add_le_add p.right q.right).trans h),?_⟩⟩
  · rw [show (b+d)-(a+c)=(b-a)+(d-c) by ring]
    exact (abs_add_le ..).trans err
  · rw [show (b-d)-(a-c)=(b-a)-(d-c) by ring]
    exact (abs_sub ..).trans err

private theorem product {a b c d A B δ : ℝ} (p : Delta a b A δ) (q : Delta c d B δ)
    (hA : 1≤A) (hB : 1≤B) (hδ : 0≤δ) : Delta (a*c) (b*d) (2*(A*B)) δ := by
  have positive : 0≤A*B := mul_nonneg (by linarith) (by linarith)
  constructor
  · rw [abs_mul]
    exact (mul_le_mul p.left q.left (abs_nonneg _) (by linarith)).trans (by linarith)
  · rw [abs_mul]
    exact (mul_le_mul p.right q.right (abs_nonneg _) (by linarith)).trans (by linarith)
  · rw [show b*d-a*c = (b-a)*d+a*(d-c) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have u := mul_le_mul p.error q.right (abs_nonneg _) (mul_nonneg (by linarith) hδ)
    have v := mul_le_mul p.left q.error (abs_nonneg _) (by linarith)
    linarith only [u,v]

private theorem propagate {B : ℕ} {x : I→ℚ} {y : I→ℝ} {δ : ℝ}
    (bound : ∀ i,bounded (x i) B) (move : ∀ i,|y i-(x i:ℝ)|≤δ) (hd : 0≤δ) (small : δ≤1) (p : Expr I) :
    Delta ((p.eval x:ℚ):ℝ) (p.eval y) ((2:ℝ)^(p.bits B)) δ := by
  induction p with
  | var i =>
    have pos : 1≤(2:ℝ)^B := one_le_pow₀ (by norm_num)
    have u := abs_cast (bound i)
    have err := move i
    have v : |y i|≤δ+(2:ℝ)^B := (by
      calc |y i| = |(y i-(x i:ℝ))+(x i:ℝ)| := by ring_nf
           _ ≤ _ := (abs_add_le ..).trans (add_le_add err u))
    dsimp only [Expr.bits,Expr.eval];rw [pow_succ]
    exact ⟨by linarith,by linarith,err.trans (le_mul_of_one_le_left hd (by linarith))⟩
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    have u : 1≤(2:ℝ)^(p.bits B) := one_le_pow₀ (by norm_num)
    have v : 1≤(2:ℝ)^(q.bits B) := one_le_pow₀ (by norm_num)
    dsimp only [Expr.bits,Expr.eval]
    rw [pow_succ,pow_add,mul_comm _ 2]
    push_cast
    first | exact (combine hp hq u v hd).1 | exact (combine hp hq u v hd).2 | exact product hp hq u v hd

private def ex (i : L) : Expr (L×Bool) := .var (i,false)
private def ey (i : L) : Expr (L×Bool) := .var (i,true)
private def eO (a b c : L) : Expr (L×Bool) :=
  .sub (.mul (.sub (ex b) (ex a)) (.sub (ey c) (ey a))) (.mul (.sub (ey b) (ey a)) (.sub (ex c) (ex a)))
private def eQ (i : L) : Expr (L×Bool) := .add (.mul (ex i) (ex i)) (.mul (ey i) (ey i))
private def eD (a b c j : L) : Expr (L×Bool) :=
  .sub (.add (.sub (.mul (eQ a) (eO b c j)) (.mul (eQ b) (eO a c j))) (.mul (eQ c) (eO a b j)))
    (.mul (eQ j) (eO a b c))
private def coord (p : L → A×A) (z : L×Bool) := if z.2 then (p z.1).2 else (p z.1).1

private theorem moves {L : Type*} {p : L→GridCurves.Point} {q : L→IncirclePolynomial.Point}
    {B : ℕ} {u : ℝ} (bound : ∀ i,pointBound (p i) B)
    (near : ∀ i,Box u (q i-GridCurves.realPoint (p i))) :
    (∀ z,bounded (coord p z) B) ∧ ∀ z,|coord q z-((coord p z:ℚ):ℝ)|≤u := by
  constructor
  · rintro ⟨i,j⟩
    cases j
    · exact (bound i).1
    · exact (bound i).2
  · rintro ⟨i,j⟩
    cases j
    · simpa [coord,GridCurves.realPoint] using (near i).1
    · simpa [coord,GridCurves.realPoint] using (near i).2

theorem orient_change {a b c : GridCurves.Point} {a' b' c' : IncirclePolynomial.Point} {B : ℕ}
    {u : ℝ} (ha : pointBound a B) (hb : pointBound b B) (hc : pointBound c B)
    (ma : Box u (a'-GridCurves.realPoint a)) (mb : Box u (b'-GridCurves.realPoint b))
    (mc : Box u (c'-GridCurves.realPoint c)) (small : u≤1) :
    |IncirclePolynomial.orient a' b' c'-GridCurves.orient a b c|≤constP B*u := by
  let p : Fin 3→GridCurves.Point:=![a,b,c]
  let q : Fin 3→IncirclePolynomial.Point:=![a',b',c']
  obtain ⟨bd,mv⟩:=moves (p:=p) (q:=q) (B:=B) (u:=u) (by intro i; fin_cases i <;> simpa [p])
    (by intro i; fin_cases i <;> simpa [p,q])
  have hu : 0≤u := (abs_nonneg _).trans ma.1
  have d:=(propagate bd mv hu small (eO 0 1 2)).error
  have ev : (eO (0:Fin 3) 1 2).eval (coord q)=IncirclePolynomial.orient a' b' c' := by
    simp [eO,ex,ey,Expr.eval,coord,IncirclePolynomial.orient,q]
  have ep : ((eO (0:Fin 3) 1 2).eval (coord p):ℚ)=GridCurves.orient a b c := by
    simp [eO,ex,ey,Expr.eval,coord,GridCurves.orient,p]
  have cap : (eO (0:Fin 3) 1 2).bits B≤certBits B := by simp [certBits,eO,ex,ey,Expr.bits]; omega
  rw [ev,ep] at d
  have mono : (2:ℝ)^((eO (0:Fin 3) 1 2).bits B)≤2^certBits B := pow_le_pow_right₀ (by norm_num) cap
  have cp : ((constP B:ℚ):ℝ)=(2:ℝ)^certBits B := by simp [constP]
  rw [cp]
  exact d.trans (mul_le_mul_of_nonneg_right mono hu)

theorem incircle_change {a b c e : GridCurves.Point} {a' b' c' e' : IncirclePolynomial.Point}
    {B : ℕ} {u : ℝ} (ha : pointBound a B) (hb : pointBound b B) (hc : pointBound c B)
    (he : pointBound e B) (ma : Box u (a'-GridCurves.realPoint a))
    (mb : Box u (b'-GridCurves.realPoint b)) (mc : Box u (c'-GridCurves.realPoint c))
    (me : Box u (e'-GridCurves.realPoint e)) (small : u≤1) :
    |IncirclePolynomial.incircle a' b' c' e'-GridCurves.incircle a b c e|≤constP B*u := by
  let p : Fin 4→GridCurves.Point:=![a,b,c,e]
  let q : Fin 4→IncirclePolynomial.Point:=![a',b',c',e']
  obtain ⟨bd,mv⟩:=moves (p:=p) (q:=q) (B:=B) (u:=u) (by intro i; fin_cases i <;> simpa [p])
    (by intro i; fin_cases i <;> simpa [p,q])
  have hu : 0≤u := (abs_nonneg _).trans ma.1
  have d:=(propagate bd mv hu small (eD 0 1 2 3)).error
  have ev : (eD (0:Fin 4) 1 2 3).eval (coord q)=IncirclePolynomial.incircle a' b' c' e' := by
    simp [eD,eQ,eO,ex,ey,Expr.eval,coord,IncirclePolynomial.incircle,IncirclePolynomial.normSq,
      IncirclePolynomial.orient,pow_two,q]
  have ep : ((eD (0:Fin 4) 1 2 3).eval (coord p):ℚ)=GridCurves.incircle a b c e := by
    simp [eD,eQ,eO,ex,ey,Expr.eval,coord,GridCurves.incircle,GridCurves.normSq,GridCurves.orient,
      pow_two,p]
  have cap : (eD (0:Fin 4) 1 2 3).bits B≤certBits B := by
    simp [certBits,eD,eQ,eO,ex,ey,Expr.bits]; omega
  rw [ev,ep] at d
  have mono : (2:ℝ)^((eD (0:Fin 4) 1 2 3).bits B)≤2^certBits B := pow_le_pow_right₀ (by norm_num) cap
  have cp : ((constP B:ℚ):ℝ)=(2:ℝ)^certBits B := by simp [constP]
  rw [cp]
  exact d.trans (mul_le_mul_of_nonneg_right mono hu)

private theorem add_rotate (d : Dir) (p q : IncirclePolynomial.Point) :
    rotateReal d (p+q)=rotateReal d p+rotateReal d q := by
  cases d <;> ext <;> simp [rotateReal,add_comm]

private theorem inverse (d : Dir) (p : IncirclePolynomial.Point) :
    rotateReal d (rotateReal (GeometryLinear.back d) p)=p := by
  cases d <;> ext <;> simp [GeometryLinear.back,rotateReal]

private theorem box (d : Dir) {h : ℝ} {p : IncirclePolynomial.Point} (hp : Box h p) :
    Box h (rotateReal d p) := by
  obtain ⟨hx,hy⟩:=hp
  cases d <;> simp [rotateReal,Box,hx,hy]

private theorem inc_rotate (d : Dir) (a b c z : IncirclePolynomial.Point) :
    IncirclePolynomial.incircle (rotateReal d a) (rotateReal d b) (rotateReal d c) (rotateReal d z)=
      IncirclePolynomial.incircle a b c z := by
  cases d <;> simp [rotateReal,IncirclePolynomial.incircle,IncirclePolynomial.orient,
    IncirclePolynomial.normSq] <;> ring

private theorem rotate_zero (d : Dir) : rotateReal d 0=0 := by
  cases d <;> ext <;> simp [rotateReal]

theorem cell_remainder (c : Cell) (v : Fin 4→IncirclePolynomial.Point) {u : ℝ}
    (hv : ∀ i,Box u (v i)) (hu : u≤1) :
    |(-hand c/4)*IncirclePolynomial.incircle (GridCurves.realPoint (site c 0)+v 0)
        (GridCurves.realPoint (site c 1)+v 1) (GridCurves.realPoint (site c 2)+v 2)
        (GridCurves.realPoint (site c 3)+v 3)-GeometryLinear.linear c v|≤160*u^2 := by
  let V (i : Fin 4) := rotateReal (GeometryLinear.back c.dir) (v i)
  let o := LatticePacking.centre c.pos
  have wf (i : Fin 4) :
      GridCurves.realPoint (site c i)+v i=rotateReal c.dir (reference c i+V i)+o := by
    rw [add_rotate,inverse,←local_eq]
    change _=(GridCurves.realPoint (site c i)-o+v i)+o
    abel
  rw [wf,wf,wf,wf,DecisionPerturbation.translated,inc_rotate]
  exact DecisionReadout.linear_error (kind c.shape) (hand_cases c) c.t
    (box _ (hv 0)) (box _ (hv 1)) (box _ (hv 2)) (box _ (hv 3)) hu

theorem cell_change (B : ℕ) (c : Cell) (v : Fin 4→IncirclePolynomial.Point) {u : ℝ}
    (hv : ∀ i,Box u (v i)) (hu : u≤1) :
    |(-hand c/4)*IncirclePolynomial.incircle (GridCurves.realPoint (site c 0)+v 0)
        (GridCurves.realPoint (site c 1)+v 1) (GridCurves.realPoint (site c 2)+v 2)
        (GridCurves.realPoint (site c 3)+v 3)-GeometryLinear.linear c v|≤constP B*u^2 :=
  (cell_remainder c v hv hu).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast large B) (sq_nonneg u))

theorem cell_base (c : Cell) :
    (-hand c/4)*IncirclePolynomial.incircle (GridCurves.realPoint (site c 0))
      (GridCurves.realPoint (site c 1)) (GridCurves.realPoint (site c 2))
      (GridCurves.realPoint (site c 3))=0 := by
  have h:=cell_remainder c (fun _=>0) (u:=0) (fun _=>⟨by simp,by simp⟩) (by norm_num)
  have z : GeometryLinear.linear c (fun _=>0)=0 := by
    simp [GeometryLinear.linear,DecisionReadout.value,rotate_zero,IncirclePolynomial.dot]
  simp only [add_zero,z,sub_zero] at h
  have q : (160:ℝ)*0^2=0 := by norm_num
  rw [q] at h
  exact abs_nonpos_iff.mp h

theorem keeps_sign {a b ρ : ℝ} (lower : ρ≤|a|) (close : |b-a|<ρ) : sameSign a b := by
  obtain ⟨l,r⟩:=abs_lt.mp (close.trans_le lower)
  unfold sameSign
  rcases le_or_gt 0 a with h|h
  · rw [abs_of_nonneg h] at l r
    constructor <;> constructor <;> intro _ <;> linarith
  · rw [abs_of_neg h] at l r
    constructor <;> constructor <;> intro _ <;> linarith

theorem preserved {L : Type*} {p : L→GridCurves.Point} {q : L→IncirclePolynomial.Point} {B : ℕ}
    {u : ℝ} (bound : ∀ i,pointBound (p i) B) (near : ∀ i,Box u (q i-GridCurves.realPoint (p i)))
    (small : u≤1) (gap : (constP B:ℝ)*u<rStar B) :
    StabilityFaces.Preserves (fun i=>GridCurves.realPoint (p i)) q := by
  constructor
  · intro a b c nz
    have nz' : GridCurves.orient (p a) (p b) (p c)≠0 := by
      intro z
      apply nz
      change IncirclePolynomial.orient _ _ _=0
      rw [GridCurves.orient_real,z]
      simp
    have lower : ((rStar B:ℚ):ℝ)≤|((GridCurves.orient (p a) (p b) (p c):ℚ):ℝ)| := by
      exact_mod_cast orient_lower (bound a) (bound b) (bound c) nz'
    have ch:=orient_change (bound a) (bound b) (bound c) (near a) (near b) (near c) small
    change sameSign (IncirclePolynomial.orient _ _ _) (IncirclePolynomial.orient _ _ _)
    rw [GridCurves.orient_real]
    exact keeps_sign lower (ch.trans_lt gap)
  · intro a b c j nz
    have nz' : GridCurves.incircle (p a) (p b) (p c) (p j)≠0 := by
      intro z
      apply nz
      change IncirclePolynomial.incircle _ _ _ _=0
      rw [GridCurves.incircle_real,z]
      simp
    have lower : ((rStar B:ℚ):ℝ)≤|((GridCurves.incircle (p a) (p b) (p c) (p j):ℚ):ℝ)| := by
      exact_mod_cast incircle_lower (bound a) (bound b) (bound c) (bound j) nz'
    have ch:=incircle_change (bound a) (bound b) (bound c) (bound j) (near a) (near b) (near c)
      (near j) small
    change sameSign (IncirclePolynomial.incircle _ _ _ _) (IncirclePolynomial.incircle _ _ _ _)
    rw [GridCurves.incircle_real]
    exact keeps_sign lower (ch.trans_lt gap)

end MostLikelyDelaunay.StabilityConstants

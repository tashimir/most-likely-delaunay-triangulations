-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullChain

namespace MostLikelyDelaunay.HullRoof
open IncirclePolynomial HullGeometry HullSupport HullInside
open HullChain hiding slope

noncomputable def clipped (m i : ℕ) (p : Point) : Point :=
  (p.1,p.2-max 0 (height m i p))
noncomputable def chain (m : ℕ) (X : ℕ→Point) (k : ℕ) : Point :=
  if k%2=0 then lower m (k/2) else clipped m (k/2) (X (k/2))

@[simp] theorem even (m : ℕ) (X : ℕ→Point) (i : ℕ) : chain m X (2*i)=lower m i := by simp [chain]
@[simp] theorem odd (m : ℕ) (X : ℕ→Point) (i : ℕ) : chain m X (2*i+1)=clipped m i (X i) := by
  simp only [chain,show (2*i+1)%2≠0 by omega,ite_false,show (2*i+1)/2=i by omega]

theorem clip_height (m i : ℕ) (p : Point) : height m i (clipped m i p)=min 0 (height m i p) := by
  rcases le_total 0 (height m i p) with e|e
  · rw [min_eq_left e]
    change p.2-max 0 (height m i p)-HullSupport.slope m i*p.1+20*i*(i+1:ℝ)=0
    rw [max_eq_right e];unfold height;ring
  · rw [min_eq_right e]
    simp [clipped,max_eq_left e]

theorem near_x (m i : ℕ) (p : Point) (small:|p.1-(middle m i).1|≤1) :
    9≤p.1-(lower m i).1 ∧ 9≤(lower m (i+1)).1-p.1 := by
  have eq : (middle m i).1=20*(i:ℝ)+10 := by simp [middle,lower,smul_eq_mul];ring
  rw [eq] at small
  obtain ⟨hl,hr⟩:=abs_le.mp small
  simp [lower]; constructor <;> linarith

theorem slope_bounds {m i : ℕ} (act:i<m) (p : Point)
    (hx:|p.1-(middle m i).1|≤1/(m+1:ℝ)) (hy:|p.2-(middle m i).2|≤1) :
    let g:=HullSupport.slope m i
    let a:=HullChain.slope (lower m i) (clipped m i p)
    let b:=HullChain.slope (clipped m i p) (lower m (i+1))
    g-1/2≤a ∧ a≤g ∧ g≤b ∧ b≤g+1/2 := by
  intro g a b
  have xs:=near_x m i p (hx.trans ((div_le_one (by positivity)).2 (by linarith [show 0≤(m:ℝ) by positivity])))
  have E:=stable act hx hy
  have mid:height m i (middle m i)=0 := by
    rw [middle,blend m i _ _ (by ring)]; simp [lower_value]
  rw [mid,sub_zero] at E
  have lo : -2≤height m i (clipped m i p) := by rw [clip_height];exact le_min (by norm_num) (abs_le.mp E).1
  have hi : height m i (clipped m i p)≤0 := by rw [clip_height];exact min_le_left _ _
  have edge1:=lower_value m i i
  simp only [sub_self,mul_zero,zero_mul] at edge1
  let c:=clipped m i p
  have xl : 0<c.1-(lower m i).1 := by change 0<p.1-(lower m i).1;linarith [xs.1]
  have xr : 0<(lower m (i+1)).1-c.1 := by change 0<(lower m (i+1)).1-p.1;linarith [xs.2]
  have x9 : 9≤c.1-(lower m i).1 ∧ 9≤(lower m (i+1)).1-c.1 := xs
  change -2≤c.2-g*c.1+20*i*(i+1:ℝ) at lo
  change c.2-g*c.1+20*i*(i+1:ℝ)≤0 at hi
  change (lower m i).2-g*(lower m i).1+20*i*(i+1:ℝ)=0 at edge1
  have endzero : height m i (lower m (i+1))=0 := by rw [lower_value];push_cast;ring
  change (lower m (i+1)).2-g*(lower m (i+1)).1+20*i*(i+1:ℝ)=0 at endzero
  change g-1/2≤(c.2-(lower m i).2)/(c.1-(lower m i).1) ∧
    (c.2-(lower m i).2)/(c.1-(lower m i).1)≤g ∧ g≤((lower m (i+1)).2-c.2)/((lower m (i+1)).1-c.1) ∧
    ((lower m (i+1)).2-c.2)/((lower m (i+1)).1-c.1)≤g+1/2
  refine ⟨(le_div_iff₀ xl).2 ?_,(div_le_iff₀ xl).2 ?_,(le_div_iff₀ xr).2 ?_,(div_le_iff₀ xr).2 ?_⟩ <;>
    linarith only [lo,hi,edge1,endzero,x9.1,x9.2]

theorem monotone {m : ℕ} (X : ℕ→Point)
    (hx:∀ i,i<m → |(X i).1-(middle m i).1|≤1/(m+1:ℝ))
    (hy:∀ i,i<m → |(X i).2-(middle m i).2|≤1) :
    (∀ k,k<2*m → (chain m X k).1<(chain m X (k+1)).1) ∧
    (∀ i j,i≤j → j<2*m → HullChain.slope (chain m X i) (chain m X (i+1))≤
      HullChain.slope (chain m X j) (chain m X (j+1))) := by
  let f (k:ℕ):=HullChain.slope (chain m X k) (chain m X (k+1))
  have cut (i:ℕ) (e:i<m) : 9≤(X i).1-(lower m i).1 ∧ 9≤(lower m (i+1)).1-(X i).1 :=
    near_x m i _ ((hx i e).trans ((div_le_one (by positivity)).2 (by linarith [show 0≤(m:ℝ) by positivity])))
  constructor
  · intro k hk
    let i:=k/2
    have act:i<m := by dsimp [i];omega
    obtain ⟨l,r⟩:=cut i act
    rcases (show k=2*i ∨ k=2*i+1 by dsimp [i];omega) with e|e
    · rw [e,even,odd];change (lower m i).1<(X i).1;linarith only [l]
    · rw [e,odd,show 2*i+1+1=2*(i+1) by omega,even]
      change (X i).1<(lower m (i+1)).1;linarith only [r]
  · have step (k:ℕ) (hk:k+1<2*m) : f k≤f (k+1) := by
      let i:=k/2
      have act:i<m := by dsimp [i];omega
      have s:=slope_bounds act (X i) (hx i act) (hy i act)
      rcases (show k=2*i ∨ k=2*i+1 by dsimp [i];omega) with e|e
      · dsimp only [f]; rw [e,even,odd,show 2*i+1+1=2*(i+1) by omega,even]
        exact s.2.1.trans s.2.2.1
      · have nxt:i+1<m := by omega
        have s':=slope_bounds nxt (X (i+1)) (hx _ nxt) (hy _ nxt)
        dsimp only [f];rw [e,odd,show 2*i+1+1=2*(i+1) by omega,even,odd]
        apply s.2.2.2.trans
        apply le_trans _ s'.1
        simp [HullSupport.slope];linarith
    intro i j le stop
    change f i≤f j
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j _ ih => exact (ih (by omega)).trans (step j stop)

end MostLikelyDelaunay.HullRoof

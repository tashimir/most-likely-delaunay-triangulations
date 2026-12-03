-- Supports "Rounding Gaussian coordinates" in the paper.
import MostLikelyDelaunay.QuantilePlane

namespace MostLikelyDelaunay.NormalSearch

structure Dyadic where
  num : ℤ
  level : ℕ
  deriving Repr, DecidableEq

def Dyadic.value (d : Dyadic) : ℚ := d.num/(2:ℚ)^d.level

structure Result where
  point : Dyadic
  queries : ℕ
  deriving Repr

private def next (z : Result) : Result := ⟨z.point,z.queries+1⟩

def search (A : ℚ→ℚ) (v τ : ℚ) (K : ℕ) (s : ℕ) (a : ℤ) : ℕ → Result
  | 0=>⟨⟨a,s⟩,0⟩
  | n+1=>
    let y:=A (Dyadic.value ⟨a,s⟩)
    if |y-v|≤τ then ⟨⟨a,s⟩,1⟩
    else if y<v then next (search A v τ K (s+1) (2*a+K) n)
    else next (search A v τ K (s+1) (2*a-K) n)

theorem budget (A : ℚ→ℚ) (v τ : ℚ) (K s : ℕ) (a : ℤ) (n : ℕ)
    (fits : |a| + K ≤ (K:ℤ)*2^s) :
    let z:=search A v τ K s a n
    z.queries≤n ∧ z.point.level≤s+n ∧ |z.point.num|+K≤(K:ℤ)*2^z.point.level := by
  induction n generalizing s a with
  | zero=>exact ⟨by rfl,by simp [search],fits⟩
  | succ n ih=>
    simp only [search]
    split
    · exact ⟨by simp,by simp,fits⟩
    · have up : |2*a+(K:ℤ)|+K≤K*2^(s+1) := by
        have h:=abs_add_le (2*a) (K:ℤ)
        rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2),abs_of_nonneg (Int.natCast_nonneg K)] at h
        rw [pow_succ];linarith
      have down : |2*a-(K:ℤ)|+K≤K*2^(s+1) := by
        have h:=abs_sub (2*a) (K:ℤ)
        rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2),abs_of_nonneg (Int.natCast_nonneg K)] at h
        rw [pow_succ];linarith
      split
      · obtain ⟨cost,depth,h⟩:=ih _ _ up
        exact ⟨Nat.succ_le_succ cost,by dsimp [next];omega,h⟩
      · obtain ⟨cost,depth,h⟩:=ih _ _ down
        exact ⟨Nat.succ_le_succ cost,by dsimp [next];omega,h⟩

def x (s : ℕ) (a : ℤ) : ℝ := (Dyadic.value ⟨a,s⟩ : ℚ)
noncomputable def radius (K s : ℕ) : ℝ := K/(2:ℝ)^s

private theorem x_cast (s : ℕ) (a : ℤ) : x s a=(a:ℝ)/(2:ℝ)^s := by
  simp [x,Dyadic.value]

private theorem sub_radius (K s : ℕ) (a : ℤ) :
    x (s+1) (2*a-K)=x s a-radius K (s+1) := by
  simp only [x_cast,radius,pow_succ,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  field_simp

private theorem add_radius (K s : ℕ) (a : ℤ) :
    x (s+1) (2*a+K)=x s a+radius K (s+1) := by
  simp only [x_cast,radius,pow_succ,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  field_simp

private theorem halves (K s : ℕ) : 2*radius K (s+1)=radius K s := by
  simp [radius,pow_succ]
  ring

theorem accuracy (F : ℝ→ℝ) (A : ℚ→ℚ) (v τ : ℚ) (e : ℝ)
    (margin : e≤(τ:ℝ)) (K : ℕ)
    (eval : ∀ r : ℚ, |(r:ℝ)|≤K → |(A r:ℝ)-F r|≤e)
    (lip : ∀ u v : ℝ, |F u-F v|≤|u-v|)
    (s : ℕ) (a : ℤ) (n : ℕ)
    (bound : |x s a|+radius K s≤K)
    (left : F (x s a-radius K s)≤(v:ℝ))
    (right : (v:ℝ)≤F (x s a+radius K s))
    (small : radius K (s+n)≤(τ:ℝ)+e) :
    |F ((search A v τ K s a n).point.value : ℚ)-v|≤(τ:ℝ)+e := by
  induction n generalizing s a with
  | zero=>
    change |F (x s a)-v|≤_
    have r : 0≤radius K s:=by unfold radius;positivity
    have h1:=lip (x s a) (x s a-radius K s)
    have h2:=lip (x s a) (x s a+radius K s)
    rw [show x s a-(x s a-radius K s)=radius K s by ring,abs_of_nonneg r,abs_le] at h1
    rw [show x s a-(x s a+radius K s)= -radius K s by ring,abs_neg,abs_of_nonneg r,abs_le] at h2
    change radius K s ≤ _ at small
    rw [abs_le];constructor <;> linarith only [h1.2,h2.1,left,right,small]
  | succ n ih=>
    let r:=Dyadic.value ⟨a,s⟩
    have z : (r:ℝ)=x s a:=rfl
    have pos : 0≤radius K (s+1):=by unfold radius;positivity
    have step:=halves K s
    have q:=eval r (by rw [z];linarith)
    simp only [search]
    split
    · rename_i h
      have hh : |(A r:ℝ)-v|≤(τ:ℝ) := by exact_mod_cast h
      change |F (r:ℝ)-v|≤_
      rw [abs_le] at hh q ⊢;constructor <;> linarith only [hh.1,hh.2,q.1,q.2]
    · rename_i far
      have hh : (τ:ℝ) < |(A r:ℝ)-v|:=by exact_mod_cast lt_of_not_ge far
      have finalSmall : radius K (s+1+n)≤(τ:ℝ)+e := by simpa [Nat.add_assoc,Nat.add_comm 1] using small
      have q' := abs_le.mp q
      split
      · rename_i lt
        have ylt : (A r:ℝ)<v:=by exact_mod_cast lt
        rw [abs_of_neg (by linarith)] at hh
        apply ih _ _ ?_ ?_ ?_ finalSmall
        · rw [add_radius];have b:=abs_add_le (x s a) (radius K (s+1));rw [abs_of_nonneg pos] at b;linarith
        · rw [add_radius,add_sub_cancel_right];rw [←z];linarith only [q'.1,q'.2,hh,margin]
        · rw [add_radius,show x s a+radius K (s+1)+radius K (s+1)=x s a+radius K s by linarith];exact right
      · rename_i nlt
        have yle : (v:ℝ)≤A r:=by exact_mod_cast le_of_not_gt nlt
        rw [abs_of_nonneg (by linarith)] at hh
        apply ih _ _ ?_ ?_ ?_ finalSmall
        · rw [sub_radius];have b:=abs_sub (x s a) (radius K (s+1));rw [abs_of_nonneg pos] at b;linarith
        · rw [sub_radius,show x s a-radius K (s+1)-radius K (s+1)=x s a-radius K s by linarith];exact left
        · rw [sub_radius,sub_add_cancel];rw [←z];linarith only [q'.1,q'.2,hh,margin]

end MostLikelyDelaunay.NormalSearch

-- Supports "The most probable convex hull" in the paper.
import MostLikelyDelaunay.HullInside

namespace MostLikelyDelaunay.HullChain
open IncirclePolynomial

noncomputable def slope (a b : Point) : ℝ := (b.2-a.2)/(b.1-a.1)
noncomputable def line (a b : Point) (x : ℝ) : ℝ := a.2+slope a b*(x-a.1)
noncomputable def side (a b z : Point) : ℝ := z.2-line a b z.1

theorem first (a b : Point) : side a b a=0 := by simp [side,line]

theorem second (a b : Point) (hx:a.1<b.1) : side a b b=0 := by
  simp [side,line,slope,sub_ne_zero.mpr hx.ne']

theorem increment (a b p q : Point) (hx:p.1<q.1) :
    side a b q-side a b p=(slope p q-slope a b)*(q.1-p.1) := by
  have sec : slope p q*(q.1-p.1)=q.2-p.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hx.ne')
  unfold side line
  linear_combination -sec

theorem convex_above (a b : Point) : Convex ℝ {z | 0≤side a b z} := by
  intro p hp q hq t u ht hu one
  change 0≤side a b p at hp
  change 0≤side a b q at hq
  change 0≤side a b (t • p+u • q)
  have eq : side a b (t • p+u • q)=t*side a b p+u*side a b q := by
    simp only [side,line,Prod.smul_fst,Prod.smul_snd,Prod.snd_add,Prod.fst_add,smul_eq_mul]
    linear_combination (a.2-slope a b*a.1)*one
  rw [eq];exact add_nonneg (mul_nonneg ht hp) (mul_nonneg hu hq)

theorem supporting (a : ℕ→Point) (n : ℕ)
    (xs : ∀ k,k<n → (a k).1<(a (k+1)).1)
    (inc : ∀ i j, i≤j → j<n → slope (a i) (a (i+1))≤slope (a j) (a (j+1)))
    {k : ℕ} (edge:k<n) {i : ℕ} (point:i≤n) : 0≤side (a k) (a (k+1)) (a i) := by
  let H (j:ℕ):=side (a k) (a (k+1)) (a j)
  have left : ∀ j,j≤k → H k≤H j := by
    intro j hj
    have chain : ∀ s,j+s≤k → H (j+s)≤H j := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        intro cap
        have hp : j+s<k := by omega
        have step:=increment (a k) (a (k+1)) (a (j+s)) (a (j+s+1)) (xs _ (by omega))
        have sign:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (inc _ _ hp.le edge))
          (sub_nonneg.mpr (xs (j+s) (by omega)).le)
        exact (sub_nonpos.mp (step.trans_le sign)).trans (ih (by omega))
    have eq:j+(k-j)=k := Nat.add_sub_of_le hj
    simpa only [eq] using chain (k-j) eq.le
  have right : ∀ j,k≤j → j≤n → H k≤H j := by
    intro j hj hnj
    have chain : ∀ s,k+s≤n → H k≤H (k+s) := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        intro bound
        have small : k+s<n := by omega
        have step:=increment (a k) (a (k+1)) (a (k+s)) (a (k+s+1)) (xs _ small)
        have sign:=mul_nonneg (sub_nonneg.mpr (inc k (k+s) (by omega) small)) (sub_nonneg.mpr (xs _ small).le)
        exact (ih (by omega)).trans (sub_nonneg.mp (step.symm ▸ sign))
    have eq:k+(j-k)=j := Nat.add_sub_of_le hj
    simpa only [eq] using chain (j-k) (by omega)
  have zero : H k=0 := first _ _
  change 0≤H i
  rw [←zero]
  rcases le_total i k with e|e
  exacts [left i e,right i e point]

def closedPolygon (a : ℕ→Point) (n : ℕ) (T : ℝ) : Set Point :=
  convexHull ℝ ((a '' Set.Iic n) ∪ {((a 0).1,T),((a n).1,T)})

theorem slice (a : ℕ→Point) (n : ℕ) (T : ℝ)
    (xs : ∀ k,k<n → (a k).1<(a (k+1)).1)
    (inc : ∀ i j,i≤j → j<n → slope (a i) (a (i+1))≤slope (a j) (a (j+1)))
    (below : ∀ i,i≤n → (a i).2≤T)
    {k : ℕ} (edge:k<n) (p : Point) (left:(a k).1≤p.1) (right:p.1≤(a (k+1)).1) :
    p∈closedPolygon a n T ↔ line (a k) (a (k+1)) p.1≤p.2 ∧ p.2≤T := by
  let start:=a k
  let stop:=a (k+1)
  let K:=closedPolygon a n T
  have mx : ∀ i j,i≤j → j≤n → (a i).1≤(a j).1 := by
    intro i j h h'
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j _ ih => exact (ih (by omega)).trans (xs j (by omega)).le
  have a0:=mx 0 k (Nat.zero_le _) edge.le
  have an:=mx (k+1) n (by omega) le_rfl
  have xord:=xs k edge
  have cv : Convex ℝ K := convex_convexHull ..
  have vertex (i : ℕ) (hi:i≤n) : a i∈K := subset_convexHull ℝ _ (Or.inl ⟨i,hi,rfl⟩)
  have topLeft : ((a 0).1,T)∈K := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
  have topRight : ((a n).1,T)∈K := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
  constructor
  · intro hp
    have hs : (a '' Set.Iic n) ∪ {((a 0).1,T),((a n).1,T)} ⊆ {z | 0≤side start stop z} := by
      rintro z (⟨i,hi,rfl⟩|rfl|rfl)
      · exact supporting a n xs inc edge hi
      · change 0≤T-line start stop (a 0).1
        have h:=supporting a n xs inc edge (Nat.zero_le n)
        change 0≤(a 0).2-line start stop (a 0).1 at h
        linarith [below 0 (Nat.zero_le n)]
      · change 0≤T-line start stop (a n).1
        have h:=supporting a n xs inc edge (le_refl n)
        change 0≤(a n).2-line start stop (a n).1 at h
        linarith [below n le_rfl]
    have ht : (a '' Set.Iic n) ∪ {((a 0).1,T),((a n).1,T)} ⊆ {z:Point | z.2≤T} := by
      rintro z (⟨i,hi,rfl⟩|rfl|rfl)
      · exact below i hi
      · exact (le_refl T)
      · exact (le_refl T)
    have cvT : Convex ℝ {z:Point | z.2≤T} := by
      intro x hx y hy t u ht hu norm
      change x.2≤T at hx
      change y.2≤T at hy
      change t*x.2+u*y.2≤T
      nlinarith only [mul_le_mul_of_nonneg_left hx ht,mul_le_mul_of_nonneg_left hy hu,congrArg (fun x:ℝ=>x*T) norm]
    exact ⟨sub_nonneg.mp (convexHull_min hs (convex_above _ _) hp),convexHull_min ht cvT hp⟩
  · rintro ⟨hlo,hhi⟩
    have blend (P Q : Point) (inP:P∈K) (inQ:Q∈K) (u : ℝ) (hu:0≤u) (lu:u≤1) :
        (1-u) • P+u • Q∈K := cv inP inQ (sub_nonneg.mpr lu) hu (by ring)
    have segmentX (P Q : Point) (inP:P∈K) (inQ:Q∈K) (h:P.1<Q.1)
        (lp:P.1≤p.1) (rp:p.1≤Q.1) : (p.1,line P Q p.1)∈K := by
      let u:=(p.1-P.1)/(Q.1-P.1)
      have d:=sub_pos.mpr h
      have eq:=blend P Q inP inQ u (div_nonneg (sub_nonneg.mpr lp) d.le)
        ((div_le_one d).2 (by linarith))
      have ux : u*(Q.1-P.1)=p.1-P.1 := div_mul_cancel₀ _ d.ne'
      have pair : (1-u) • P+u • Q=(p.1,line P Q p.1) := by
        apply Prod.ext
        · change (1-u)*P.1+u*Q.1=p.1
          linarith only [ux]
        · change (1-u)*P.2+u*Q.2=P.2+(Q.2-P.2)/(Q.1-P.1)*(p.1-P.1)
          dsimp only [u];ring
      exact pair ▸ eq
    have loIn:=segmentX start stop (vertex k edge.le) (vertex (k+1) edge) xord left right
    have hiIn:=segmentX _ _ topLeft topRight (a0.trans_lt (xord.trans_le an)) (a0.trans left) (right.trans an)
    change (p.1,line (_,T) (_,T) p.1)∈K at hiIn
    simp only [line,slope,sub_self,zero_div,zero_mul,add_zero] at hiIn
    let y:=line start stop p.1
    by_cases same:y=T
    · have ycoord : p.2=T := by change y≤p.2 at hlo;linarith
      have ep : (p.1,T)=p := Prod.ext rfl ycoord.symm
      exact ep ▸ hiIn
    · have d:0<T-y := sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) same)
      let u:=(p.2-y)/(T-y)
      have touch:=blend _ _ loIn hiIn u (div_nonneg (sub_nonneg.mpr hlo) d.le) ((div_le_one d).2 (by linarith))
      have uy : u*(T-y)=p.2-y := div_mul_cancel₀ _ d.ne'
      have pair : (1-u) • (p.1,y)+u • (p.1,T)=p := by
        apply Prod.ext
        · change (1-u)*p.1+u*p.1=p.1; ring
        · change (1-u)*y+u*T=p.2; linarith only [uy]
      exact pair ▸ touch

end MostLikelyDelaunay.HullChain

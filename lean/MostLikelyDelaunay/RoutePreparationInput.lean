-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RoutePreparation
import MostLikelyDelaunay.OrthogonalCost

namespace MostLikelyDelaunay.RoutePreparation

open BarOutline BitArithmeticWords OrthogonalVisibility

def vertexInput (w : ℕ) (i : ℕ) : List ℚ → List ℚ → List ℚ → Meter (List IndexedBar)
  | l::ls,r::rs,y::ys =>
    let rest := vertexInput w (i+1) ls rs ys
    ⟨(i,⟨l.num,r.num,y.num⟩)::rest.val,rest.cost+40*w+40⟩
  | _,_,_ => ⟨[],2⟩

theorem vertexEncoded {n : ℕ} (w i) (L R H : Fin n → ℕ) :
    let out := vertexInput w i (List.ofFn fun x => (L x:ℚ)) (List.ofFn fun x => (R x:ℚ))
      (List.ofFn fun x => (H x:ℚ))
    out.val=List.ofFn (fun x => (i+x.val,⟨L x,R x,H x⟩)) ∧ out.cost=2+n*(40*w+40) := by
  induction n generalizing i with
  | zero => simp [List.ofFn_zero,vertexInput]
  | succ n ih =>
    have h := ih (i+1) (fun x => L x.succ) (fun x => R x.succ) (fun x => H x.succ)
    simp only [List.ofFn_succ,Fin.val_zero,Nat.add_zero,Fin.val_succ,vertexInput,Rat.num_natCast]
    obtain ⟨v,c⟩ := h
    constructor
    · rw [v]; simp [Nat.add_comm,Nat.add_left_comm]
    · rw [c,Nat.add_mul n 1,one_mul]; omega

def edgeInput (w : ℕ) : List ℚ → List (ℕ×ℕ) → Meter (List Entry)
  | x::xs,p::ps =>
    let rest := edgeInput w xs ps
    ⟨⟨p.1,p.2,x.num⟩::rest.val,rest.cost+24*w+22⟩
  | _,_ => ⟨[],2⟩

theorem edgeEncoded {m : ℕ} (w : ℕ) (X A B : Fin m → ℕ) :
    let out := edgeInput w (List.ofFn fun e => (X e:ℚ)) (List.ofFn fun e => (A e,B e))
    out.val=List.ofFn (fun e => ⟨A e,B e,X e⟩) ∧ out.cost=2+m*(24*w+22) := by
  induction m with
  | zero => simp [edgeInput]
  | succ m ih =>
    have h := ih (fun e => X e.succ) (fun e => A e.succ) (fun e => B e.succ)
    simp only [List.ofFn_succ,edgeInput,Rat.num_natCast]
    obtain ⟨v,c⟩ := h
    exact ⟨by rw [v],by rw [c,Nat.add_mul m 1,one_mul]; omega⟩

def fromColumns (w : ℕ) (coords : OrthogonalCost.Output) (ids : List (ℕ×ℕ)) :
    Meter (List OutlineData × List Grid) :=
  let b := vertexInput w 0 coords.1.1 coords.1.2 coords.2.1
  let e := edgeInput w coords.2.2 ids
  let out := runTable w b.val e.val
  ⟨out.val,b.cost+e.cost+out.cost+8⟩

def afterNormalization {n m} (D : Bars n m) :=
  fromColumns (W (bound n m)) (OrthogonalCost.normalize.val (OrthogonalCost.data D))
    (List.ofFn fun e => ((D.low e).val,(D.high e).val))

theorem from_normalized {n m} (D : Bars n m) :
    let w := W (bound n m)
    (afterNormalization D).val=(run D).val ∧
    (afterNormalization D).cost=(run D).cost+(2+n*(40*w+40))+(2+m*(24*w+22))+8 := by
  let w := W (bound n m)
  obtain ⟨b,bc⟩ := vertexEncoded w 0 (left D) (right D) (level D)
  obtain ⟨e,ec⟩ := edgeEncoded w (column D) (fun e => (D.low e).val) (fun e => (D.high e).val)
  dsimp only [w] at b bc e ec
  simp only [Nat.zero_add] at b
  simp only [afterNormalization,OrthogonalCost.normalize_exact,fromColumns,b,e,bc,ec,run]
  constructor
  · rfl
  · change (2+n*(40*w+40))+(2+m*(24*w+22))+(run D).cost+8 =
        (run D).cost+(2+n*(40*w+40))+(2+m*(24*w+22))+8
    omega

theorem polynomial_from_columns {n m} (D : Bars n m) (cubic : VisibilityOutline.DegreeThree D) :
    (afterNormalization D).cost ≤ 1100000000*(n+1)^4 := by
  rw [(from_normalized D).2]
  have h := polynomial D cubic
  have hm := VisibilityOutline.edge_count D cubic
  have box := VisibilityOutline.quadratic_grid hm
  have hw : W (bound n m) ≤ 12200*(n+1)^2 := by
    unfold W OutlineCost.word; have := Nat.log2_le_self (4*(bound n m+40)+8)
    have pos : 1≤(n+1)^2 := Nat.one_le_pow _ _ (by omega)
    omega
  calc
    _ ≤ 1000000000*(n+1)^4+(2+n*(40*(12200*(n+1)^2)+40))+
      (2+3*n*(24*(12200*(n+1)^2)+22))+8 := by gcongr
    _ ≤ _ := by ring_nf; omega

end MostLikelyDelaunay.RoutePreparation

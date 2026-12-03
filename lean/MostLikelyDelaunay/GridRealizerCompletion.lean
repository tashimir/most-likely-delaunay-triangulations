-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.GridRealizerBits
namespace MostLikelyDelaunay.GridRealizer

open BitArithmeticWords GridCurves FaceCost RoutingInput DrawingToCells ContactLayoutFromDrawing PlaneLayoutGrid PlaneLayoutFromGrid
theorem inputWidth_of_edges (P : GridInput n m) (hm : m≤3*n)
    (small : ∀ v, P.x v≤2*4^n ∧ P.y v≤2*4^n) :
    width (PlaneLayoutGridTables.input P) ≤ 80*(n+1)^2+3 := by
  let N := n+1

  have one (a : ℕ) (h : a≤3*N) : width (a:ℚ)≤3*N+2 := by
    change (RationalClearance.height (a:ℚ)).log2+1 ≤ _
    simp only [RationalClearance.height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
    have := Nat.log2_le_self (max a 1); dsimp [N] at *; omega
  have coordWidth (a : ℕ) (ha : a≤2*4^n) : width (a:ℚ)≤3*N+2 := by
    have bound : RationalClearanceBits.bounded (a:ℚ) (2*n+1) := by
      unfold RationalClearanceBits.bounded RationalClearance.height
      simp only [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
      rw [pow_succ,pow_mul]
      apply max_le
      · norm_num; omega
      · exact Nat.mul_pos (Nat.pow_pos (by decide) (n:=n)) (by decide)
    have := widthBound bound; dsimp [N]; omega
  have endBound (v : Fin n) := one v.val (by dsimp [N]; omega)
  have vertex (v : Fin n) : width (PlaneLayoutGridTables.vertex P v)+1≤20*N := by
    have a := endBound v
    have b := coordWidth (P.x v) (small v).1
    have c := coordWidth (P.y v) (small v).2
    change width (v.val:ℚ)+(width (P.x v:ℚ)+width (P.y v:ℚ)+1)+1+1≤_
    dsimp [N] at *; omega
  have edge (e : Fin m) : width (PlaneLayoutGridTables.edge P e)+1≤20*N := by
    have a := one e.val (by dsimp [N]; omega)
    have b := endBound (P.g e).1; have c := endBound (P.g e).2
    change width (e.val:ℚ)+(width ((P.g e).1.val:ℚ)+width ((P.g e).2.val:ℚ)+1)+1+1≤_
    dsimp [N] at *; omega
  have sum {A : Type} {r : ℕ} [Width A] (f : Fin r→A) (h : ∀ v,width (f v)+1≤20*N) :
      width (List.ofFn f)≤r*(20*N)+1 := by
    have h0 : 1≤20*N := by dsimp [N]; omega
    have w := listWidth_bound (List.ofFn f) (20*N-1) (by
      intro a ha; obtain ⟨v,rfl⟩ := List.mem_ofFn.mp ha; have := h v; omega)
    rwa [List.length_ofFn,Nat.sub_add_cancel h0] at w
  have a := sum _ vertex; have b := sum _ edge
  change width (List.ofFn (PlaneLayoutGridTables.vertex P))+width (List.ofFn (PlaneLayoutGridTables.edge P))+1≤_
  have counts := Nat.mul_le_mul_right (20*N) (show n+m≤4*N by dsimp [N]; omega)
  rw [Nat.add_mul] at counts
  change _ ≤ 80*N^2+3
  nlinarith only [a,b,counts]

theorem inputWidth (P : GridInput n m) (degree : Cubic P.g)
    (small : ∀ v, P.x v≤2*4^n ∧ P.y v≤2*4^n) :
    width (PlaneLayoutGridTables.input P) ≤ 80*(n+1)^2+3 :=
  inputWidth_of_edges P (VisibilityOutline.edge_count (PlaneLayoutDrawing.bars (drawing P))
    (degree_preserved (represents P) degree)) small

theorem gridCompletion (t u : ℚ) (ht : 0<t ∧ t<1/4) (hu : 0<u ∧ u<1/4) :
    ∃ C k : ℕ, ∀ {n m} (P : GridInput n m), meetsOnlyAtEnds P → Cubic P.g →
    (∀ v,P.x v≤2*4^n ∧ P.y v≤2*4^n) →
    let r := run n m (PlaneLayoutGridTables.input P) t u
    CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 ∧
    r.val.2.length≤96643*(n+1)^3 ∧ r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤C*(n+1)^k := by
  obtain ⟨c,k,all⟩ := PlaneLayoutFromGrid.construct
  let b := 88+width t+width u
  refine ⟨c*b^k,2*k,fun {n m} P good d small => ?_⟩
  obtain ⟨ready,faces,count,time⟩ := all P good d ht hu
  have h := inputWidth P d small
  have multiple := Nat.mul_le_mul_right (width t+width u+8) (show 1≤(n+1)^2 by nlinarith [Nat.zero_le n, Nat.zero_le (n*n)])
  have scale : size (PlaneLayoutGridTables.input P) t u+1≤b*(n+1)^2 := by
    unfold size; dsimp only [b]; nlinarith only [multiple,h]
  refine ⟨ready,faces,count,time.trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left scale k)).trans_eq ?_)⟩
  rw [mul_pow,←pow_mul,Nat.mul_assoc]
end MostLikelyDelaunay.GridRealizer

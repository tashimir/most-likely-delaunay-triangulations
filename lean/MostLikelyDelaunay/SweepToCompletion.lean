-- Supplements the formalization described in "Which results are verified in Lean, and under which hypotheses?".
import MostLikelyDelaunay.ContactLayoutFromDrawing
import MostLikelyDelaunay.RoutingCertificate
import MostLikelyDelaunay.OrthogonalSweepK4
import MostLikelyDelaunay.RouteDrawingTape

namespace MostLikelyDelaunay.SweepToCompletion

open OrthogonalVisibility OrthogonalSweep FaceCost DrawingToCells RoutingInput ContactLayoutFromDrawing

def size (n m : ℕ) (t t' : ℚ) := n+m+2+width t+width t'

theorem encoded {n m} {S : Schedule n m} {G : Edges n m} (hs : Scheduled S G) (t t' : ℚ) :
    encodingSize (drawing S) t t'+1≤50*(size n m t t')^2 := by
  let r := n+m+2
  let N := size n m t t'
  have geom := OrthogonalSweepTables.data_width hs
  have one (u : Fin n) : width (u.val:ℚ)≤r+2 := by
    have h : RationalClearance.height (u.val:ℚ)=max u.val 1 := by simp [RationalClearance.height]
    change (RationalClearance.height _).log2+1≤r+2
    rw [h]; have := Nat.log2_le_self (max u.val 1); have := u.isLt; dsimp [r]; omega
  let ep := List.ofFn fun e => (((S.low e).val:ℚ),((S.high e).val:ℚ))
  have pairs : width ep≤m*(2*r+6)+1 := by
    have h := listWidth_bound ep (2*r+5) (by
      intro p hp; obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hp
      have lo := one (S.low e); have hi := one (S.high e)
      change width ((S.low e).val:ℚ)+width ((S.high e).val:ℚ)+1≤_; omega)
    simpa [ep] using h
  change width (OrthogonalCost.data (drawing S))+width ep+width t+width t'+n+m+1+1≤50*N^2
  have rle : r ≤ N := by dsimp [r,N,size]; omega
  have sq := Nat.pow_le_pow_left rle 2
  have inp : m≤N := by dsimp [N,size]; omega
  have product := Nat.mul_le_mul inp (show 2*r+6≤2*N+6 by omega)
  have pos : 1≤N := by dsimp [N,size]; omega
  have lt' : width t+width t'+n+m+2=N := by dsimp [N,size]; omega
  change width _≤32*r^2 at geom
  nlinarith only [sq,product,geom,pairs,pos,lt',Nat.mul_le_mul inp (Nat.zero_le N),
    Nat.mul_self_le_mul_self pos,Nat.mul_le_mul_left N pos]

theorem from_sweep : ∃ C k : ℕ, ∀ {n m} (G : Edges n m) (S : Schedule n m),
    Cubic G → Scheduled S G → ∀ {t t' : ℚ}, (0<t ∧ t<1/4) → (0<t' ∧ t'<1/4) →
    let r := runSweep S t t'
    CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 ∧
      r.val.2.length≤96643*(n+1)^3 ∧
      r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤C*(size n m t t')^k := by
  obtain ⟨a,i,layout⟩ := from_drawing
  refine ⟨10008+a*50^i,max 4 (2*i),fun {n m} G S cubic hs {t t'} ht ht' => ?_⟩
  obtain ⟨clear,rep⟩ := embedding hs
  obtain ⟨input,spec,count,time⟩ := layout G (drawing S) rep cubic clear ht ht'
  obtain ⟨val,cost⟩ := sweep_value hs t t'
  let N := size n m t t'
  have pos : 0<N := by dsimp [N,size]; omega
  have rle : n+m+2≤N := by dsimp [N,size]; omega
  have prep := (OrthogonalSweepTables.run_exact hs).2.trans ((OrthogonalSweepTables.budget_bound n m).trans
    (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left rle 4)))
  have cp := Nat.mul_le_mul (show m+1≤N by omega) (show 8*(n+m+2)≤8*N by omega)
  have cp' : (m+1)*(8*(n+m+2))≤8*N^4 := by
    have more := Nat.pow_le_pow_right pos (show 2≤4 by decide)
    calc _ ≤ N*(8*N) := cp
         _ = 8*N^2 := by ring
         _ ≤ 8*N^4 := Nat.mul_le_mul_left 8 more
  have scale := Nat.pow_le_pow_left (encoded hs t t') i
  have geom := time.trans (Nat.mul_le_mul_left _ scale)
  change _ ≤ a*(50*N^2)^i at geom
  rw [mul_pow,←pow_mul,←Nat.mul_assoc] at geom
  dsimp only; rw [val,cost]
  refine ⟨input,spec,count,?_⟩
  have pre : (OrthogonalSweepTables.run S).cost+(m+1)*(8*(n+m+2))≤10008*N^4 := by
    have := Nat.add_le_add prep cp'; omega
  change _ ≤ (10008+a*50^i)*N^max 4 (2*i)
  rw [Nat.add_mul 10008 (a*50^i), Nat.add_assoc ((OrthogonalSweepTables.run S).cost + _)]
  apply Nat.add_le_add
  · exact pre.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left ..)))
  · exact geom.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right ..)))

theorem fixed_parameters : ∃ C k : ℕ, ∀ {n m} (G : Edges n m) (S : Schedule n m),
    Cubic G → Scheduled S G →
    let r := runSweep S (1/8) (1/16)
    CompletionInput r.val.1 r.val.2 ∧ r.val.2.length≤96643*(n+1)^3 ∧
      r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤C*(n+1)^k := by
  obtain ⟨a,k,all⟩ := from_sweep
  let b := width (1/8:ℚ)+width (1/16:ℚ)+6
  refine ⟨a*b^k,k,fun {n m} G S cubic hs => ?_⟩
  obtain ⟨h,_,count,time⟩ := all G S cubic hs (t:=1/8) (t':=1/16) (by norm_num) (by norm_num)
  have hm := VisibilityOutline.edge_count (drawing S) (degree_preserved (embedding hs).2 cubic)
  have small : size n m (1/8) (1/16)≤b*(n+1) := by
    have h : 4*n ≤ b*n := Nat.mul_le_mul_right n (by dsimp [b]; omega)
    rw [Nat.mul_add, Nat.mul_one]; dsimp [size,b] at *; omega
  refine ⟨h,count,time.trans ((Nat.mul_le_mul_left a (Nat.pow_le_pow_left small k)).trans_eq ?_)⟩
  rw [mul_pow,Nat.mul_assoc]

theorem drawing_tape_bound : ∃ C k : ℕ, ∀ {n m} (G : Edges n m) (D : Bars n m),
    Represents D G → Cubic G → Clear D → ∀ {t t' : ℚ}, (0<t ∧ t<1/4) → (0<t' ∧ t'<1/4) →
    let r := runDrawing D t t'
    r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤C*((RouteDrawingTape.input D t t').length+1)^k := by
  obtain ⟨a,k,bound⟩ := from_drawing
  refine ⟨a*8^k,k,fun {n m} G D same cubic clear {t u} ht hu => ?_⟩
  have time := (bound G D same cubic clear ht hu).2.2.2
  have size_le := RouteDrawingTape.encoding_bound D t u
  exact time.trans ((Nat.mul_le_mul_left a (Nat.pow_le_pow_left size_le k)).trans_eq (by rw [mul_pow,Nat.mul_assoc]))

theorem k4 {t t' : ℚ} (ht : 0<t ∧ t<1/4) (ht' : 0<t' ∧ t'<1/4) :
    let r := runSweep K4.sweep t t'
    CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 := by
  obtain ⟨_,_,h⟩ := from_sweep
  have checked := h K4.graph K4.sweep K4.cubic K4.certified ht ht'
  exact ⟨checked.1,checked.2.1⟩

theorem graph_with_bridge {t t' : ℚ} (ht : 0<t ∧ t<1/4) (ht' : 0<t' ∧ t'<1/4) :
    let D := RoutingCertificate.joined
    let r := runDrawing D t t'
    CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 := by
  let D := RoutingCertificate.joined
  let G (e : Fin 15) := (D.high e,D.low e)
  have same : Represents D G := fun _ => Or.inr ⟨rfl,rfl⟩
  have cubic : Cubic G := RoutingCertificate.joined_cubic
  obtain ⟨_,_,h⟩ := from_drawing
  have checked := h G D same cubic RoutingCertificate.joined_clear ht ht'
  exact ⟨checked.1,checked.2.1⟩

end MostLikelyDelaunay.SweepToCompletion

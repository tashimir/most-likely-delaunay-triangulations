-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneLayoutGridTables

namespace MostLikelyDelaunay.PlaneLayoutFromGrid

open BitArithmeticWords GridCurves FaceCost RoutingInput DrawingToCells ContactLayoutFromDrawing PlaneLayoutGrid

def labels (rs : List (ℚ×ℚ)) := rs.map (fun z => (z.1.num.natAbs,z.2.num.natAbs))

def run (n m : ℕ) (x : PlaneLayoutGridTables.Input) (t u : ℚ) :
    Meter (List Point × List Point) :=
  let p := PlaneLayoutGridTables.program
  let tables := p.val x
  let result := PlaneLayoutCompletion.run n m tables.1 (labels tables.2) t u
  ⟨result.val,p.cost x+8*(width tables.2+1)+result.cost⟩

def size (x : PlaneLayoutGridTables.Input) (t u : ℚ) := width x + width t+width u+4

theorem construct : ∃ C k : ℕ, ∀ {n m} (P : GridInput n m),
    meetsOnlyAtEnds P → Cubic P.g →
    ∀ {t u : ℚ}, (0<t ∧ t<1/4) → (0<u ∧ u<1/4) →
    let x := PlaneLayoutGridTables.input P
    let r := run n m x t u
    CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 ∧
      r.val.2.length≤96643*(n+1)^3 ∧
      r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤C*(size x t u+1)^k := by
  obtain ⟨a,i,main⟩ := PlaneLayoutCompletion.polynomial
  let pre := PlaneLayoutGridTables.program
  let extra : P := .times (.k 9) (.plus pre.cap (.k 1))
  let span : P := .plus pre.cap (.times (.k 2) .var)
  let cap : P := .plus extra (.times (.k a) (powP span i))
  obtain ⟨c,k,budget⟩ := cap.power
  refine ⟨c,k,fun {n m} P ok cubic {t u} ht hu => ?_⟩
  let D := drawing P
  let x := PlaneLayoutGridTables.input P
  let N := size x t u
  let E := List.ofFn (fun e => (((lower P e).val:ℚ),((upper P e).val:ℚ)))
  have prep : pre.val x=(PlaneLayoutTables.input D,E) := PlaneLayoutGridTables.prepare_exact P
  have graph := degree_preserved (represents P) cubic
  have d3 : Cubic (PlaneLayoutDrawing.edges D) := fun v => (Nat.add_comm _ _).trans (graph v)
  obtain ⟨input,sp,count,time⟩ := main D (rows P) (no_crossings P ok) d3 ht hu
  have exactLabels : labels E=endpoints (PlaneLayoutDrawing.bars D) := by
    simp [labels,E,endpoints,PlaneLayoutDrawing.bars,D,drawing,List.map_ofFn,Function.comp_def]
  have cap0 := (pre.valid x).trans (pre.cap.monotone (show width x≤N by dsimp only [N,size]; omega))
  rw [prep] at cap0
  change width (PlaneLayoutTables.input D)+width E+1+pre.cost x≤pre.cap.atN N at cap0
  have nm : n+m≤width x := by
    have n0 := length_le_width x.1; have m0 := length_le_width x.2
    change (List.ofFn (PlaneLayoutGridTables.vertex P)).length≤width x.1 at n0
    change (List.ofFn (PlaneLayoutGridTables.edge P)).length≤width x.2 at m0
    rw [List.length_ofFn] at n0 m0
    change n+m ≤ width x.1+width x.2+1; omega
  have enc : PlaneLayoutCompletion.size D t u+1≤span.atN N := by
    change width (PlaneLayoutTables.input D)+width E+width t+width u+n+m+2+1≤pre.cap.atN N+2*N
    dsimp only [N,size] at *; omega
  have time' := time.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left enc i))
  have overhead : pre.cost x+8*(width E+1) ≤ extra.atN N := by change _ ≤ 9*(pre.cap.atN N+1); omega
  dsimp only
  change PlaneLayoutGridTables.program.val x=_ at prep
  dsimp only [run]; rw [prep]; dsimp only; rw [exactLabels]
  refine ⟨input,sp,count,?_⟩
  rw [Nat.add_assoc]
  apply (Nat.add_le_add overhead time').trans
  simpa only [cap,FaceCost.P.atN,powP_at,N] using budget N

theorem grid_size (P : GridInput n m) (degree : Cubic P.g)
    (small : ∀ v, P.x v≤2*n ∧ P.y v≤2*n) :
    width (PlaneLayoutGridTables.input P) ≤ 80*(n+1)^2+3 := by
  let N := n+1
  have hm := VisibilityOutline.edge_count (PlaneLayoutDrawing.bars (drawing P)) (degree_preserved (represents P) degree)
  have one (a : ℕ) (h : a≤3*N) : width (a:ℚ)≤3*N+2 := by
    change (RationalClearance.height (a:ℚ)).log2+1 ≤ _
    simp only [RationalClearance.height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
    have := Nat.log2_le_self (max a 1); dsimp [N] at *; omega
  have endBound (v : Fin n) := one v.val (by dsimp [N]; omega)
  have vertex (v : Fin n) : width (PlaneLayoutGridTables.vertex P v)+1≤20*N := by
    have a := endBound v
    have b := one (P.x v) (by have := (small v).1; dsimp [N]; omega)
    have c := one (P.y v) (by have := (small v).2; dsimp [N]; omega)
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

theorem linear_grid (t u : ℚ) (ht : 0<t ∧ t<1/4) (hu : 0<u ∧ u<1/4) :
    ∃ C k : ℕ, ∀ {n m} (P : GridInput n m), meetsOnlyAtEnds P → Cubic P.g →
    (∀ v,P.x v≤2*n ∧ P.y v≤2*n) →
    let r := run n m (PlaneLayoutGridTables.input P) t u
    CompletionInput r.val.1 r.val.2 ∧ CompletionTheorem.Specification r.val.1 r.val.2 ∧
    r.val.2.length≤96643*(n+1)^3 ∧ r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤C*(n+1)^k := by
  obtain ⟨c,k,all⟩ := construct
  let b := 88+width t+width u
  refine ⟨c*b^k,2*k,fun {n m} P good d small => ?_⟩
  obtain ⟨ready,faces,count,time⟩ := all P good d ht hu
  have h := grid_size P d small
  have multiple := Nat.mul_le_mul_right (width t+width u+8) (show 1≤(n+1)^2 by nlinarith [Nat.zero_le n, Nat.zero_le (n*n)])
  have scale : size (PlaneLayoutGridTables.input P) t u+1≤b*(n+1)^2 := by
    unfold size; dsimp only [b]; nlinarith only [multiple,h]
  refine ⟨ready,faces,count,time.trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left scale k)).trans_eq ?_)⟩
  rw [mul_pow,←pow_mul,Nat.mul_assoc]

end MostLikelyDelaunay.PlaneLayoutFromGrid

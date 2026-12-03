-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRawBounds
import MostLikelyDelaunay.GridCheckExactBits

namespace MostLikelyDelaunay.GridEdgeListProducer
open PlaneEmbeddingForest PlaneLayoutGrid PlaneLayoutGridTables FaceCost BitArithmeticWords RoutingInput

private theorem list_cap {A : Type} [Width A] (xs : List A) {w : ℕ} (pos : 1≤w)
    (bound : ∀ a∈xs,width a+1≤w) : width xs ≤ xs.length*w+1 := by
  have h := listWidth_bound xs (w-1) (fun a ha => by have := bound a ha; omega)
  simpa only [Nat.sub_add_cancel pos] using h

theorem table_width (es : List (Port n)) (out : Output es) (ok : compute es=some out)
    (degree : Cubic es.get) : width (input out.grid)≤300*(es.length+1)^2+3 := by
  let m := es.length
  have nv : n≤2*m := used_labels es (cubic_present es degree)
  have short (a : ℕ) (h : a<2^(30*m+4)) : width (a:ℚ)≤30*m+5 := by
    apply widthBound
    change max a 1≤2^(30*m+4)
    exact max_le h.le (Nat.one_le_pow _ _ (by decide))
  have idWidth (v : ℕ) (le : v≤2*m) : width (v:ℚ) ≤ 2*m+2 := by
    change (RationalClearance.height (v:ℚ)).log2+1≤_
    simp only [RationalClearance.height,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
    have z := Nat.log2_le_self (max v 1); omega
  have vertexWidth (v : Fin n) : width (vertex out.grid v)+1≤100*(m+1) := by
    obtain ⟨x,y⟩ := cubic_width es out ok degree v
    have i := idWidth v.val (by omega)
    have j := short _ x; have k := short _ y
    change width (v.val:ℚ)+(width (out.grid.x v:ℚ)+width (out.grid.y v:ℚ)+1)+1+1≤_
    omega
  have edgeWidth (e : Fin m) : width (edge out.grid e)+1≤100*(m+1) := by
    have i := idWidth e.val (by omega)
    have j := idWidth (out.grid.g e).1.val (by have := (out.grid.g e).1.isLt; omega)
    have k := idWidth (out.grid.g e).2.val (by have := (out.grid.g e).2.isLt; omega)
    change width (e.val:ℚ)+(width ((out.grid.g e).1.val:ℚ)+width ((out.grid.g e).2.val:ℚ)+1)+1+1≤_
    omega
  have vs := list_cap (List.ofFn (vertex out.grid)) (w:=100*(m+1)) (by omega)
    (fun a ha => by obtain ⟨v,rfl⟩ := List.mem_ofFn.mp ha; exact vertexWidth v)
  have es' := list_cap (List.ofFn (edge out.grid)) (w:=100*(m+1)) (by omega)
    (fun a ha => by obtain ⟨e,rfl⟩ := List.mem_ofFn.mp ha; exact edgeWidth e)
  rw [List.length_ofFn] at vs es'
  have both := Nat.mul_le_mul_right (100*(m+1)) (show n+m≤3*(m+1) by omega)
  rw [Nat.add_mul] at both
  change width (List.ofFn (vertex out.grid))+width (List.ofFn (edge out.grid))+1≤300*(m+1)^2+3
  change width (List.ofFn (edge out.grid))≤m*(100*(m+1))+1 at es'
  nlinarith only [vs,es',both]

theorem checked_cell_time (t u : ℚ) (ht : 0<t ∧ t<1/4) (hu : 0<u ∧ u<1/4) :
    ∃ A k : ℕ, ∀ {n} (es : List (Port n)) (out : Output es), compute es=some out → Cubic es.get →
    let x := input out.grid
    let r := PlaneLayoutFromGrid.run n es.length x t u
    GridDrawingCheckBits.program.val x=true ∧ DrawingToCells.CompletionInput r.val.1 r.val.2 ∧
    CompletionTheorem.Specification r.val.1 r.val.2 ∧ r.val.2.length≤96643*(n+1)^3 ∧
    GridDrawingCheckBits.program.cost x+r.cost+CompletionTheorem.bitTime r.val.1 r.val.2≤A*(es.length+1)^k := by
  obtain ⟨C,i,check⟩ := GridDrawingCheckBits.polynomial
  obtain ⟨D,j,run⟩ := PlaneLayoutFromGrid.construct
  let b := 310+width t+width u
  refine ⟨(C+D)*b^(i+j),2*(i+j),fun {n} es out ok cubic => ?_⟩
  obtain ⟨ready,spec,count,time⟩ := run out.grid out.planar (out.labels ▸ cubic) ht hu
  let w := width (input out.grid)
  have h := table_width es out ok cubic
  have one : 1≤(es.length+1)^2 := Nat.one_le_pow _ _ (by omega)
  have comp := Nat.mul_le_mul_right (width t+width u+10) one
  have lim : PlaneLayoutFromGrid.size (input out.grid) t u+1≤b*(es.length+1)^2 := by
    unfold PlaneLayoutFromGrid.size; dsimp only [b]; nlinarith only [h,comp,one]
  have sm : width (input out.grid)+1≤b*(es.length+1)^2 := le_trans (by unfold PlaneLayoutFromGrid.size; omega) lim
  have first := (check (input out.grid)).trans (Nat.mul_le_mul_left C
    ((Nat.pow_le_pow_left sm i).trans (Nat.pow_le_pow_right (by dsimp [b]; positivity) (Nat.le_add_right i j))))
  have second := time.trans (Nat.mul_le_mul_left D ((Nat.pow_le_pow_left lim j).trans
    (Nat.pow_le_pow_right (by dsimp [b]; positivity) (Nat.le_add_left j i))))
  refine ⟨(GridDrawingCheckBits.recognizes out.grid).2 out.planar,ready,spec,count,?_⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add first second).trans_eq (by rw [←Nat.add_mul,mul_pow,←pow_mul,Nat.mul_assoc])

end MostLikelyDelaunay.GridEdgeListProducer

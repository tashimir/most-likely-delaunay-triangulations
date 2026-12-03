-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.OrthogonalSweepBits
import MostLikelyDelaunay.OrthogonalCost

namespace MostLikelyDelaunay.OrthogonalSweepTables

open OrthogonalSweep OrthogonalSweepBits BitArithmeticWords RoutingInput

def minmax (w a b : ℕ) : Meter (ℕ×ℕ) :=
  let d := ripple true w a b 1
  ⟨if d.val.2=1 then (b,a) else (a,b),d.cost+4*w+8⟩

private theorem minmax_exact {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) :
    (minmax w a b).val=(min a b,max a b) ∧ (minmax w a b).cost=28*w+10 := by
  have le := (compare_sub w a b ha hb).1
  simp only [minmax,le,ripple_cost]
  by_cases h : b≤a
  · simp [h]; omega
  · have ab := (lt_of_not_ge h).le
    simp [h,min_eq_left ab,max_eq_right ab]; omega

abbrev VRow (n m : ℕ) := (Fin n × Fin n) × (Fin m × Fin m × Fin m)
abbrev ERow (n m : ℕ) := Fin m × (Fin n × Fin n)
abbrev VOut := (ℚ × ℚ) × (ℚ × ℚ)
abbrev EOut (n : ℕ) := (ℚ × ℚ) × (Fin n × Fin n)

def vertexRows {n m} (S : Schedule n m) : List (VRow n m) :=
  List.ofFn (fun v => ((v,S.row v),S.ports v))
def edgeRows {n m} (S : Schedule n m) : List (ERow n m) :=
  List.ofFn (fun e => (e,S.low e,S.high e))

def vertex {n m} (w : ℕ) (all : List (Fin m)) (r : VRow n m) : Meter VOut :=
  let x := indexBits w r.2.1 all
  let y := indexBits w r.2.2.1 all
  let z := indexBits w r.2.2.2 all
  let t := minmax w x.val y.val
  let lo := minmax w t.val.1 z.val
  let hi := minmax w t.val.2 z.val
  ⟨((lo.val.1,hi.val.2),((r.1.1.val:ℚ),(r.1.2.val:ℚ))),
    x.cost+y.cost+z.cost+t.cost+lo.cost+hi.cost+20*w+24⟩

def edge {n m} (w : ℕ) (all : List (Fin m)) (r : ERow n m) : Meter (EOut n) :=
  let x := indexBits w r.1 all
  ⟨(((r.1.val:ℚ),(x.val:ℚ)),r.2),x.cost+12*w+18⟩

def oneVertex (w m : ℕ) := 3*(m*(51*w+18)+2)+3*(28*w+10)+20*w+24
def oneEdge (w m : ℕ) := (m*(51*w+18)+2)+12*w+18

private theorem vertex_exact {n m w} {S : Schedule n m} (all : List (Fin m)) (eq : all=orderList S)
    (labels : m<2^w) (len : all.length=m) (v : Fin n) :
    let t := vertex w all ((v,S.row v),S.ports v)
    t.val=((minCol S v,maxCol S v),((v.val:ℚ),((S.row v).val:ℚ))) ∧ t.cost≤oneVertex w m := by
  let f := S.ports v
  have key (e : Fin m) := index_exact labels.le e all (by omega)
  have small (e : Fin m) : all.idxOf e<2^w := (List.idxOf_le_length (a:=e) (l:=all)).trans_lt (by omega)
  have t := minmax_exact (small f.1) (small f.2.1)
  have a := minmax_exact ((min_le_left (all.idxOf f.1) (all.idxOf f.2.1)).trans_lt (small f.1)) (small f.2.2)
  have b := minmax_exact (max_lt (small f.1) (small f.2.1)) (small f.2.2)
  change (vertex w all ((v,S.row v),f)).val=_ ∧ (vertex w all ((v,S.row v),f)).cost≤oneVertex w m
  simp only [vertex,(key _).1,t.1,a.1,b.1,t.2,a.2,b.2]
  constructor
  · simp [f,eq,minCol,maxCol,col,Nat.cast_min,Nat.cast_max,min_assoc,max_assoc]
  · have a := (key f.1).2; have b := (key f.2.1).2; have c := (key f.2.2).2
    rw [len] at a b c
    unfold oneVertex; omega

private theorem edge_exact {n m w} {S : Schedule n m} (all : List (Fin m)) (eq : all=orderList S)
    (labels : m<2^w) (len : all.length=m) (e : Fin m) :
    let t := edge w all (e,S.low e,S.high e)
    t.val=(((e.val:ℚ),col S e),(S.low e,S.high e)) ∧ t.cost≤oneEdge w m := by
  obtain ⟨z,c⟩ := index_exact labels.le e all (by omega)
  constructor
  · change (((e.val:ℚ),((indexBits w e all).val:ℚ)),_) = _
    rw [z,eq]; rfl
  · rw [len] at c
    unfold edge oneEdge; dsimp; omega

def rows {α β : Type} (read : α → Meter β) : List α → Meter (List β)
  | [] => ⟨[],2⟩
  | x::xs => let h := read x
             let t := rows read xs
             ⟨h.val::t.val,t.cost+h.cost+4⟩

private theorem rows_bound {α β : Type} (read : α → Meter β) (meaning : α → β) (xs : List α) (cap : ℕ)
    (h : ∀ x∈xs,(read x).val=meaning x ∧ (read x).cost≤cap) :
    (rows read xs).val=xs.map meaning ∧ (rows read xs).cost≤xs.length*(cap+4)+2 := by
  induction xs with
  | nil => simp [rows]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := h x (by simp)
    obtain ⟨c,d⟩ := ih (fun z hz => h z (.tail _ hz))
    simp only [rows,a,c,List.map_cons,List.length_cons,Nat.add_mul,one_mul]
    exact ⟨trivial,by omega⟩

def layout {n m : ℕ} (w : ℕ) (events : List (Event (Fin m))) (vr : List (VRow n m)) (er : List (ERow n m)) :
    Meter (OrthogonalCost.Input × List (Fin n × Fin n)) :=
  let c := runOrder w [] events
  let vs := rows (vertex w c.val) vr
  let es := rows (edge w c.val) er
  let l := vs.val.map (fun v => v.1.1)
  let r := vs.val.map (fun v => v.1.2)
  let h := vs.val.map Prod.snd
  let x := es.val.map Prod.fst
  ⟨(((l,r),(h,x)),es.val.map Prod.snd),c.cost+vs.cost+es.cost+(vr.length+er.length+1)*(32*w+48)⟩

def word (n m : ℕ) := n+m+2

def run {n m} (S : Schedule n m) :=
  layout (word n m) (List.ofFn S.events) (vertexRows S) (edgeRows S)

def budget (n m : ℕ) :=
  let w := word n m
  20*(n+1)*(n*m+1)*(4*w+9) + (n*(oneVertex w m+4)+2) +
    (m*(oneEdge w m+4)+2) + (n+m+1)*(32*w+48)

theorem run_exact {n m} {S : Schedule n m} {G : Edges n m} (H : Scheduled S G) :
    (run S).val=(OrthogonalCost.data (drawing S),List.ofFn (fun e => (S.low e,S.high e))) ∧
    (run S).cost≤budget n m := by
  let w := word n m
  have labels : m<2^w := lt_of_le_of_lt (show m≤w by dsimp [w,word]; omega) Nat.lt_two_pow_self
  have ⟨l,_,t⟩ := grid_and_sweep_bound H (4*w+8)
  obtain ⟨horder,corder⟩ := runOrder_exact labels.le [] (List.ofFn S.events)
  change _=orderList S at horder
  let V (r : VRow n m) : VOut := ((minCol S r.1.1,maxCol S r.1.1),(r.1.1.val,r.1.2.val))
  let E (r : ERow n m) : EOut n := ((r.1.val,col S r.1),r.2)
  have ⟨vval,vtime⟩ := rows_bound (vertex w (orderList S)) V (vertexRows S) (oneVertex w m) (by
    intro z hz
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hz
    exact vertex_exact _ rfl labels l v)
  have ⟨evals,etime⟩ := rows_bound (edge w (orderList S)) E (edgeRows S) (oneEdge w m) (by
    intro z hz
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hz
    exact edge_exact _ rfl labels l e)
  change (layout w _ _ _).val=_ ∧ (layout w _ _ _).cost≤_
  simp only [layout,horder,vval,evals]
  constructor
  · simp [vertexRows,edgeRows,V,E,OrthogonalCost.data,drawing,List.map_ofFn,Function.comp_def]
  · change (runOrder w [] (List.ofFn S.events)).cost ≤ _ at corder
    have c := corder.trans t
    simp only [vertexRows,edgeRows,List.length_ofFn] at vtime etime ⊢
    change _ ≤ 20*(n+1)*(n*m+1)*(4*w+9)+(n*(oneVertex w m+4)+2)+(m*(oneEdge w m+4)+2)+(n+m+1)*(32*w+48)
    change _ ≤ 20*(n+1)*(n*m+1)*(4*w+9) at c
    omega

theorem budget_bound (n m : ℕ) : budget n m≤10000*(n+m+2)^4 := by
  unfold budget word oneVertex oneEdge; ring_nf; omega

theorem data_width {n m} {S : Schedule n m} {G : Edges n m} (H : Scheduled S G) :
    FaceCost.width (OrthogonalCost.data (drawing S)) ≤ 32*(n+m+2)^2 := by
  let T := n+m+2
  have natWidth (a : ℕ) (le : a≤T) : FaceCost.width (a:ℚ)≤T+2 := by
    change (RationalClearance.height (a:ℚ)).log2+1≤T+2
    have h : RationalClearance.height (a:ℚ)=max a 1 := by simp [RationalClearance.height]
    rw [h]; have := Nat.log2_le_self (max a 1); omega
  have eq := (grid_and_sweep_bound H 0).1
  have colWidth (e : Fin m) : FaceCost.width (col S e)≤T+2 := by
    apply natWidth
    have := List.idxOf_le_length (a:=e) (l:=orderList S)
    dsimp [T]; omega
  have minWidth (a b : ℚ) (x : FaceCost.width a≤T+2) (y : FaceCost.width b≤T+2) :
      FaceCost.width (min a b)≤T+2 := by rcases min_choice a b with h|h <;> rwa [h]
  have maxWidth (a b : ℚ) (x : FaceCost.width a≤T+2) (y : FaceCost.width b≤T+2) :
      FaceCost.width (max a b)≤T+2 := by rcases max_choice a b with h|h <;> rwa [h]
  have dims (f : Fin n → ℚ) (h : ∀v,FaceCost.width (f v)≤T+2) :
      FaceCost.width (List.ofFn f)≤n*(T+3)+1 := by
    simpa using FaceCost.listWidth_bound (List.ofFn f) (T+2)
      (fun _ hm => (List.mem_ofFn.mp hm).elim (fun v eq => eq ▸ h v))
  have ll := dims (minCol S) (fun v => minWidth _ _ (colWidth _) (minWidth _ _ (colWidth _) (colWidth _)))
  have rr := dims (maxCol S) (fun v => maxWidth _ _ (colWidth _) (maxWidth _ _ (colWidth _) (colWidth _)))
  have pairs {k} (f g : Fin k → ℚ) (hf : ∀v,FaceCost.width (f v)≤T+2)
      (hg : ∀v,FaceCost.width (g v)≤T+2) :
      FaceCost.width (List.ofFn (fun v => (f v,g v)))≤k*(2*T+6)+1 := by
    have h := FaceCost.listWidth_bound (List.ofFn (fun v => (f v,g v))) (2*T+5) (by
      intro u hu; obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hu
      change FaceCost.width (f v)+FaceCost.width (g v)+1≤2*T+5
      have := hf v; have := hg v; omega)
    simpa only [List.length_ofFn] using h
  have hh := pairs (fun v : Fin n => (v.val:ℚ)) (fun v => ((S.row v).val:ℚ))
    (fun v => natWidth _ (by have := v.isLt; dsimp [T]; omega))
    (fun v => natWidth _ (by have := (S.row v).isLt; dsimp [T]; omega))
  have xx := pairs (fun e : Fin m => (e.val:ℚ)) (col S)
    (fun e => natWidth _ (by have := e.isLt; dsimp [T]; omega)) colWidth
  change (FaceCost.width (List.ofFn (minCol S)) + FaceCost.width (List.ofFn (maxCol S)) +1) +
    (FaceCost.width (List.ofFn (fun v => ((v.val:ℚ),((S.row v).val:ℚ)))) +
     FaceCost.width (List.ofFn (fun e => ((e.val:ℚ),col S e)))+1)+1 ≤ _
  have cap : (n*(T+3)+1)+(n*(T+3)+1)+1+((n*(2*T+6)+1)+(m*(2*T+6)+1)+1)+1 ≤ 32*(n+m+2)^2 := by
    dsimp [T]; ring_nf; omega
  omega

end MostLikelyDelaunay.OrthogonalSweepTables

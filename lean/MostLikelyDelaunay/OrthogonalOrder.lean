-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.OrthogonalSolid

namespace MostLikelyDelaunay.OrthogonalOrder

open BarOutline RouteSimple RouteGeometry OrthogonalVisibility VisibilityOutline

def Three {α : Type} (x y z : α) (walk : List α) : Prop :=
  ∃ before after, walk=before++x::y::z::after

private theorem extend {α} {a b c : α} {w : List α} (h : Three a b c w) (u v : List α) :
    Three a b c (u++w++v) := by
  obtain ⟨s,t,rfl⟩ := h
  exact ⟨u++s,t++v,by simp [List.append_assoc]⟩

private theorem axis_last (a b : ℤ) (ne : a≠b) :
    ∃ l, axis a b=l++[if a<b then b-1 else b+1] := by
  let k := (b-a).natAbs-1
  have e : (b-a).natAbs=k+1 := by dsimp [k]; omega
  unfold axis
  rw [e,List.range_succ,List.map_append]
  refine ⟨_,congrArg (List.append _) ?_⟩
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  dsimp [k]; split <;> split <;> omega

private theorem vertical_last {x a b : ℤ} (ne : a≠b) :
    ∃ l, stroke (x,a) (x,b)=l++[(x,if a<b then b-1 else b+1)] := by
  obtain ⟨l,hl⟩ := axis_last a b ne
  simp only [stroke,↓reduceIte,hl,List.map_append,List.map_cons,List.map_nil]
  exact ⟨_,rfl⟩

private theorem axis_first (a b : ℤ) (sep : a+2≤b ∨ b+2≤a) :
    ∃ l, axis a b=a::(if a<b then a+1 else a-1)::l := by
  let k := (b-a).natAbs-2
  have e : (b-a).natAbs=(k+1)+1 := by dsimp [k]; omega
  unfold axis
  rw [e,List.range_succ_eq_map,List.range_succ_eq_map]
  simp only [List.map_cons,List.cons.injEq]
  refine ⟨_,?_,?_,rfl⟩ <;> split <;> simp_all <;> omega

private theorem horizontal_first {x y z : ℤ} (sep : x+2≤y ∨ y+2≤x) :
    ∃ l, stroke (x,z) (y,z)=(x,z)::(if x<y then x+1 else x-1,z)::l := by
  obtain ⟨l,hl⟩ := axis_first x y sep
  simp only [stroke,show ¬x=y by omega,↓reduceIte,hl,List.map_cons]
  exact ⟨_,rfl⟩

def before (up : Bool) (a : Arm) : Grid := (a.1,if up then outer up a-1 else outer up a+1)
def atTip (up : Bool) (a : Arm) : Grid := (a.1,outer up a)
def after (up : Bool) (a : Arm) : Grid := (if up then a.1-1 else a.1+1,outer up a)

theorem chain_three (up : Bool) (h s t : ℤ) {a : Arm} {as : List Arm} (mem : a∈as)
    (off : coord up (outer up a)<coord up (base up h)) :
    Three (before up a) (atTip up a) (after up a) (chain up h s t as) := by
  induction as generalizing s with
  | nil => simp at mem
  | cons b bs ih =>
    rcases List.mem_cons.mp mem with rfl|rest
    · let y := base up h
      let z := outer up a
      let ex := exitX up a
      change coord up z<coord up y at off
      have ne : y≠z := fun eq => lt_irrefl _ (eq ▸ off)
      have hx : a.1+2≤ex ∨ ex+2≤a.1 := by
        cases up <;> simp [ex,exitX]
        omega
      obtain ⟨l,hl⟩ := vertical_last (x:=a.1) ne
      obtain ⟨r,hr⟩ := horizontal_first (z:=z) hx
      have v : (if y<z then z-1 else z+1)=(before up a).2 := by
        cases up <;> simp only [coord,Bool.false_eq_true,↓reduceIte] at off <;>
          simp only [y,z,before,Bool.false_eq_true,↓reduceIte] <;> split <;> omega
      have u : (if a.1<ex then a.1+1 else a.1-1)=(after up a).1 := by
        cases up <;> simp [ex,exitX,after]
      change Three _ _ _ (stroke (s,y) (a.1,y) ++ (stroke (a.1,y) (a.1,z) ++
        (stroke (a.1,z) (ex,z) ++ (stroke (ex,z) (ex,y) ++ _))))
      rw [hl,hr,v,u]
      exact ⟨stroke (s,y) (a.1,y) ++ l,r ++ (stroke (ex,z) (ex,y) ++ chain up h ex t bs),
        by simp [List.append_assoc,before,atTip,after,z,ex]⟩
    · have hrec := ih (exitX up b) rest
      change Three _ _ _ (_ ++ (_ ++ (_ ++ (_ ++ chain up h (exitX up b) t bs))))
      simpa only [List.append_assoc,List.append_nil] using extend hrec
        (stroke (s,base up h) (b.1,base up h) ++ (stroke (b.1,base up h) (b.1,outer up b) ++
         (stroke (b.1,outer up b) (exitX up b,outer up b) ++
          stroke (exitX up b,outer up b) (exitX up b,base up h)))) []

def atVertex {n m} (D : Bars n m) (e : Fin m) (s : Side) : Fin n :=
  match s with | .lower => D.low e | .upper => D.high e

theorem bridge_turn {n m} (D : Bars n m) (ok : Clear D) (e : Fin m) (s : Side) :
    let E := corridor D e
    let z := mid E
    let x := E.x
    let w := boundary (outline D (atVertex D e s))
    match s with
    | .lower => Three (x,z-1) (x,z) (x-1,z) w
    | .upper => Three (x,z+3) (x,z+2) (x+1,z+2) w := by
  let E := corridor D e
  have span : E.low+100≤E.high := (chart D ok).span _ (List.mem_ofFn.mpr ⟨e,rfl⟩)
  have spread : E.low+50≤mid E ∧ mid E+50≤E.high := by unfold mid; omega
  cases s
  · let b := outline D (D.low e)
    have ha : armOf D e∈b.up :=
      List.mem_mergeSort.mpr (List.mem_map.mpr ⟨e,by simp [ends],rfl⟩)
    have t := chain_three true b.level (b.right+10) (b.left-10) ha
      (by change -(mid E) < -(E.low+10); omega)
    change Three (E.x,mid E-1) (E.x,mid E) (E.x-1,mid E) _ at t
    change Three _ _ _ (boundary b)
    rw [RouteBoundary.parts]
    simpa only [List.append_assoc] using extend t
      (chain false b.level (b.left-10) (b.right+10) b.down ++ stroke (b.right+10,b.level-10) (b.right+10,b.level+10))
      (stroke (b.left-10,b.level+10) (b.left-10,b.level-10))
  · let b := outline D (D.high e)
    have ha : armOf D e∈b.down :=
      List.mem_mergeSort.mpr (List.mem_map.mpr ⟨e,by simp [ends],rfl⟩)
    have t := chain_three false b.level (b.left-10) (b.right+10) ha
      (by change mid E+2 < E.high-10; omega)
    change Three (E.x,mid E+3) (E.x,mid E+2) (E.x+1,mid E+2) (boundary b)
    rw [RouteBoundary.parts]
    change Three (E.x,(mid E+2)+1) _ _ _
    exact extend t [] _

private theorem west_stroke {s t x y : ℤ} (high : x+1≤s) (low : t<x-1) :
    Three (x+1,y) (x,y) (x-1,y) (stroke (s,y) (t,y)) := by
  let a := (s-(x+1)).toNat
  let b := (x-2-t).toNat
  have len : (t-s).natAbs=a+(3+b) := by dsimp [a,b]; omega
  have z₀ : s-(a:ℤ)=x+1 := by dsimp [a]; omega
  have z₁ : s-((a:ℤ)+1)=x := by omega
  have z₂ : s-((a:ℤ)+2)=x-1 := by omega
  unfold stroke axis
  simp only [show ¬s=t by omega,show ¬s≤t by omega,↓reduceIte,len]
  rw [List.range_add (n:=a) (m:=3+b),List.range_add (n:=3) (m:=b),
    show List.range 3=[0,1,2] by decide]
  simp only [List.map_append,List.map_cons,List.cons_append,List.nil_append,
    add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,z₀,z₁,z₂]
  exact ⟨_,_,rfl⟩

private theorem west_three {h s t x : ℤ} {as : List Arm} (hs : x+1≤s) (ht : t<x-1)
    (hxs : ∀ a∈as, x+1≤a.1-20) :
    Three (x+1,h+10) (x,h+10) (x-1,h+10) (chain true h s t as) := by
  induction as generalizing s with
  | nil => exact west_stroke hs ht
  | cons a as ih =>
    have farther := ih (hxs a (by simp)) (fun z hz => hxs z (.tail _ hz))
    change Three _ _ _ (_ ++ (_ ++ (_ ++ (_ ++ chain true h (a.1-20) t as))))
    simpa only [List.append_assoc,List.append_nil] using extend farther
      (stroke (s,base true h) (a.1,base true h) ++ (stroke (a.1,base true h) (a.1,outer true a) ++
       (stroke (a.1,outer true a) (exitX true a,outer true a) ++
        stroke (exitX true a,outer true a) (exitX true a,base true h)))) []

theorem designated_turn {n m} (D : Bars n m) (ok : Clear D) (v : Fin n) :
    let b := outline D v
    Three (b.left+1,b.level+10) (b.left,b.level+10) (b.left-1,b.level+10) (boundary b) := by
  let b := outline D v
  have width : b.left≤b.right := by
    have r := Nat.mul_le_mul_left (m+2) (rank_monotone (ok.order v) (OrthogonalVisibility.xs D))
    change (OrthogonalVisibility.left D v:ℤ)≤(OrthogonalVisibility.right D v:ℤ)
    unfold OrthogonalVisibility.left OrthogonalVisibility.right xbase; omega
  have far (a : Arm) (ha : a∈b.up) : b.left+1≤a.1-20 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp ha)
    have eq : D.low e=v := of_decide_eq_true (List.mem_filter.mp he).2
    have low := (endpoints D ok e v (Or.inl eq.symm)).1
    change b.left+100≤(column D e:ℤ) at low
    change b.left+1≤(column D e:ℤ)-20; omega
  have t := west_three (h:=b.level) (s:=b.right+10) (t:=b.left-10) (x:=b.left)
    (by omega) (by omega) far
  change Three _ _ _ (boundary b)
  rw [RouteBoundary.parts]
  simpa only [List.append_assoc] using extend t
    (chain false b.level (b.left-10) (b.right+10) b.down ++ stroke (b.right+10,b.level-10) (b.right+10,b.level+10))
    (stroke (b.left-10,b.level+10) (b.left-10,b.level-10))

end MostLikelyDelaunay.OrthogonalOrder

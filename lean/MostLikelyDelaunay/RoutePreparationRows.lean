-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RoutePreparationWords

namespace MostLikelyDelaunay.RoutePreparation

open BitArithmeticWords BitArithmeticSigned BarOutline OrthogonalVisibility VisibilityOutline

structure Entry where
  lo : ℕ
  hi : ℕ
  x : ℤ
deriving Repr, DecidableEq

structure ArmEntry extends Entry where
  mid : ℤ
deriving Repr, DecidableEq

def entry {n m} (D : Bars n m) (e : Fin m) : Entry := ⟨D.low e,D.high e,column D e⟩
def armEntry {n m} (D : Bars n m) (e : Fin m) : ArmEntry := ⟨entry D e,(armOf D e).2⟩
def which (up : Bool) (e : ArmEntry) := if up then e.lo else e.hi
def armCoord (e : ArmEntry) : Arm := (e.x,e.mid)

def levelAt (w : ℕ) : List RouteGeometry.Bar → ℕ → Meter ℤ
  | [], _ => ⟨0,2⟩
  | b::_, 0 => ⟨b.level,8*w+8⟩
  | _::bs, k+1 => let t := levelAt w bs k; ⟨t.val,t.cost+12*w+16⟩

theorem levelAt_cost (w : ℕ) (bs : List RouteGeometry.Bar) (k : ℕ) :
    (levelAt w bs k).cost≤2+bs.length*(12*w+16) := by
  induction bs generalizing k with
  | nil => simp [levelAt]
  | cons b bs ih =>
    cases k with
    | zero => simp only [levelAt,List.length_cons,Nat.succ_mul]; omega
    | succ k =>
      have t := ih k
      change _ ≤ 2+(bs.length+1)*(12*w+16)
      rw [Nat.add_mul bs.length 1,one_mul]
      change (levelAt w bs k).cost+12*w+16≤_; omega

theorem levelAt_exact (w : ℕ) (bs : List RouteGeometry.Bar) {k : ℕ} (h : k<bs.length) :
    (levelAt w bs k).val=bs[k].level := by
  induction bs generalizing k with
  | nil => simp at h
  | cons b bs ih => cases k with
    | zero => rfl
    | succ k => exact ih (by simpa using h)

def prepareEdge (w : ℕ) (bs : List RouteGeometry.Bar) (e : Entry) : Meter ArmEntry :=
  let lo := levelAt w bs e.lo
  let hi := levelAt w bs e.hi
  let sum := plus w lo.val hi.val
  ⟨⟨e,(sum.val.toNat >>> 1:ℕ)⟩,lo.cost+hi.cost+sum.cost+12*w+12⟩

theorem edge_cost (w : ℕ) (bs : List RouteGeometry.Bar) (e : Entry) :
    (prepareEdge w bs e).cost≤2*(2+bs.length*(12*w+16))+90*w+31 := by
  have := levelAt_cost w bs e.lo; have := levelAt_cost w bs e.hi
  simp only [prepareEdge,plus_cost]; omega

theorem edge_exact {n m} (D : Bars n m) (e : Fin m) :
    (prepareEdge (W (bound n m)) (List.ofFn (bar D)) (entry D e)).val=armEntry D e := by
  have h (v : Fin n) : (levelAt (W (bound n m)) (List.ofFn (bar D)) v.val).val=(level D v:ℤ) := by
    rw [levelAt_exact _ _ (by simp)]; simp [bar]
  have lo := ((coordinate_bound D).1 (D.low e)).2.2
  have hi := ((coordinate_bound D).1 (D.high e)).2.2
  have cap := OutlineCost.fits (bound n m+40)
  have sum := plus_exact (W (bound n m)) (level D (D.low e):ℤ) (level D (D.high e):ℤ) (by simp; unfold W; omega)
  simp only [prepareEdge,armEntry,entry,armOf,RouteGeometry.mid,corridor,h,sum,Nat.shiftRight_one]
  congr 2

def select (w : ℕ) (up : Bool) (i : ℕ) : List ArmEntry → Meter (List Arm)
  | [] => ⟨[],2⟩
  | e::es =>
    let d := plus w (which up e:ℤ) (-(i:ℤ))
    let rest := select w up i es
    ⟨if d.val=0 then armCoord e::rest.val else rest.val,d.cost+rest.cost+14*w+14⟩

theorem select_cost (w : ℕ) (up : Bool) (i : ℕ) (es : List ArmEntry) :
    (select w up i es).cost=2+es.length*(92*w+33) := by
  induction es with
  | nil => simp [select]
  | cons e es ih => simp only [select,plus_cost,ih,List.length_cons,Nat.succ_mul]; omega

theorem selected {n m} (D : Bars n m) (v : Fin n) (up : Bool) :
    (select (W (bound n m)) up v (List.ofFn (armEntry D))).val=
      (ends (if up then D.low else D.high) v).map (armOf D) := by
  let endV := if up then D.low else D.high
  have lim : n≤bound n m := by unfold bound; omega
  have scan (es : List (Fin m)) :
      (select (W (bound n m)) up v (es.map (armEntry D))).val =
        (es.filter (fun e => decide (endV e=v))).map (armOf D) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have endpoint : which up (armEntry D e)=(endV e).val := by cases up <;> rfl
      have pos : (endV e).val<n := (endV e).isLt
      have cap := OutlineCost.fits (bound n m+40)
      have exactD := plus_exact (W (bound n m)) ((endV e).val:ℤ) (-(v.val:ℤ)) (by simp; unfold W; omega)
      simp only [List.map_cons,select,endpoint,exactD,ih,List.filter_cons]
      by_cases eq : endV e=v
      · simp [eq,armCoord,armEntry,armOf,entry]
      · have d : ((endV e).val:ℤ)+ -(v.val:ℤ)≠0 := by
          have := Fin.val_ne_of_ne eq; omega
        simp [eq,d]
  rw [List.ofFn_eq_map]
  exact scan _

end MostLikelyDelaunay.RoutePreparation

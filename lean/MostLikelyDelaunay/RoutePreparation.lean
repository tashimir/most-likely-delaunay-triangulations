-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.RoutePreparationRows
import MostLikelyDelaunay.RoutePreparationCorners

namespace MostLikelyDelaunay.RoutePreparation

open BarOutline BitArithmeticWords BitArithmeticSigned OrthogonalVisibility VisibilityOutline

abbrev IndexedBar := ℕ × RouteGeometry.Bar
abbrev OutlineData := Grid × List Grid

def tagged {n m} (D : Bars n m) (i : Fin n) : IndexedBar := (i.val,bar D i)

def sides (w : ℕ) (up : Bool) (i : ℕ) (rows : List ArmEntry) : Meter (List Arm) :=
  let r := select w up i rows
  let t := tiny w up r.val
  ⟨t.val,r.cost+t.cost+2⟩

theorem side_cost (w : ℕ) (up : Bool) (i : ℕ) (rows : List ArmEntry) :
    (sides w up i rows).cost≤4+rows.length*(92*w+33)+(300*w+140) := by
  have h := sort_cost w up (select w up i rows).val
  simp only [sides,select_cost]; omega

theorem side_exact {n m} (D : Bars n m) (cubic : DegreeThree D) (v : Fin n) (up : Bool) :
    (sides (W (bound n m)) up v (List.ofFn (armEntry D))).val =
      (if up then (outline D v).up else (outline D v).down) := by
  let xs := (ends (if up then D.low else D.high) v).map (armOf D)
  have len : xs.length≤3 := by
    have d := cubic v
    cases up <;> simp only [xs,List.length_map,Bool.false_eq_true,↓reduceIte] <;> omega
  have bx (a) (ha : a∈xs) : InBox (bound n m) a := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha; exact arm_bounded D e
  simp only [sides,selected]
  change (tiny (W (bound n m)) up xs).val=_
  rw [tiny_exact up xs len bx]; cases up <;> rfl

def makeOutline (w : ℕ) (rows : List ArmEntry) (vb : IndexedBar) : Meter OutlineData :=
  let d := sides w false vb.1 rows
  let u := sides w true vb.1 rows
  let g := cornersM w ⟨vb.2.left,vb.2.right,vb.2.level,d.val,u.val⟩
  ⟨g.val,d.cost+u.cost+g.cost+12*w+12⟩

def perOutline (m w : ℕ) := 2*(4+m*(92*w+33)+(300*w+140))+(1000*w+500)+12*w+12

theorem outline_result {n m} (D : Bars n m) (cubic : DegreeThree D) (v : Fin n) :
    let w := W (bound n m)
    let o := makeOutline w (List.ofFn (armEntry D)) (tagged D v)
    o.val=(start (outline D v),corners (outline D v)) ∧ o.cost≤perOutline m w := by
  let w := W (bound n m)
  let es := List.ofFn (armEntry D)
  have dn := side_exact D cubic v false
  have un := side_exact D cubic v true
  change (sides w false v es).val=(outline D v).down at dn
  change (sides w true v es).val=(outline D v).up at un
  have dc := side_cost w false v es
  have uc := side_cost w true v es
  have d := degree D cubic v
  have cc := corners_cost w (outline D v) d.le
  have box := outline_bounded D v
  change (makeOutline w es (tagged D v)).val=_ ∧ (makeOutline w es (tagged D v)).cost≤perOutline m w
  simp only [makeOutline,tagged,dn,un]
  change (cornersM w (outline D v)).val=_ ∧
    (sides w false v es).cost+(sides w true v es).cost+(cornersM w (outline D v)).cost+12*w+12 ≤ _
  refine ⟨corners_exact box,?_⟩
  have len : es.length=m := List.length_ofFn
  rw [len] at dc uc
  unfold perOutline; omega

def mkBridge (w : ℕ) (a : ArmEntry) : Meter Grid :=
  let y := plus w a.mid 1
  ⟨(a.x,y.val),y.cost+4*w+6⟩

def bridgesCost (w : ℕ) := 82*w+25

theorem bridge_result {n m} (D : Bars n m) (e : Fin m) :
    let w := W (bound n m)
    (mkBridge w (armEntry D e)).val=RouteGeometry.bridge (corridor D e) ∧
      (mkBridge w (armEntry D e)).cost=bridgesCost w := by
  obtain ⟨_,_,y,Y⟩ := arm_bounded D e
  have hh : InRange (bound n m) (armOf D e).2 := ⟨y,Y⟩
  simp only [mkBridge,armEntry,exact_shift hh (d:=1) (by decide),plus_cost,bridgesCost]
  exact ⟨rfl,by omega⟩

def runTable (w : ℕ) (bs : List IndexedBar) (es : List Entry) : Meter (List OutlineData × List Grid) :=
  let rows := mapMtr (12*w+16) (prepareEdge w (bs.map Prod.snd)) es
  let bs' := mapMtr (6*w+8) (makeOutline w rows.val) bs
  let br := mapMtr (6*w+8) (mkBridge w) rows.val
  ⟨(bs'.val,br.val),rows.cost+bs'.cost+br.cost+bs.length*(8*w+8)+12⟩

def run {n m} (D : Bars n m) :=
  runTable (W (bound n m)) (List.ofFn (tagged D)) (List.ofFn (entry D))

def budget (n m w : ℕ) := (2+m*((2*(2+n*(12*w+16))+90*w+31)+(12*w+16))) +
    (2+n*(perOutline m w+(6*w+8))) + (2+m*(bridgesCost w+(6*w+8))) + n*(8*w+8)+12

theorem prepare_table_exact {n m} (D : Bars n m) (cubic : DegreeThree D) :
    (run D).val=(List.ofFn (fun v => (start (outline D v),corners (outline D v))),
                 List.ofFn (fun e => RouteGeometry.bridge (corridor D e))) ∧
    (run D).cost≤budget n m (W (bound n m)) := by
  let w := W (bound n m)
  let es := List.ofFn (entry D)
  let vs := List.ofFn (tagged D)
  let arms := List.ofFn (armEntry D)
  have bars : vs.map Prod.snd=List.ofFn (bar D) := by simp [vs,List.map_ofFn,tagged,Function.comp_def]
  have rowsV : (mapMtr (12*w+16) (prepareEdge w (vs.map Prod.snd)) es).val=arms := by
    rw [map_val,bars]; simp [es,arms,List.map_ofFn,Function.comp_def,w,edge_exact]
  have rowsC := map_cost (12*w+16) (prepareEdge w (vs.map Prod.snd)) (xs:=es)
    (C:=2*(2+n*(12*w+16))+90*w+31) (fun a _ => by simpa [vs] using edge_cost w (vs.map Prod.snd) a)
  have ov : (mapMtr (6*w+8) (makeOutline w arms) vs).val=
      List.ofFn (fun v => (start (outline D v),corners (outline D v))) := by
    rw [map_val]; simp only [vs,List.map_ofFn,Function.comp_def]
    exact congrArg List.ofFn (funext (fun v => (outline_result D cubic v).1))
  have oc := map_cost (6*w+8) (makeOutline w arms) (xs:=vs) (C:=perOutline m w)
    (fun b hb => by obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hb; exact (outline_result D cubic v).2)
  have bv : (mapMtr (6*w+8) (mkBridge w) arms).val=
      List.ofFn (fun e => RouteGeometry.bridge (corridor D e)) := by
    rw [map_val]; simp only [arms,List.map_ofFn,Function.comp_def]
    exact congrArg List.ofFn (funext (fun e => (bridge_result D e).1))
  have bc := map_cost (6*w+8) (mkBridge w) (xs:=arms) (C:=bridgesCost w)
    (fun a ha => by obtain ⟨e,rfl⟩ := List.mem_ofFn.mp ha; exact (bridge_result D e).2.le)
  change (runTable w vs es).val=_ ∧ (runTable w vs es).cost≤budget n m w
  simp only [runTable,rowsV,ov,bv,true_and]
  have ls : es.length=m := List.length_ofFn
  have lv : vs.length=n := List.length_ofFn
  have la : arms.length=m := List.length_ofFn
  rw [ls] at rowsC; rw [lv] at oc; rw [la] at bc
  rw [lv]; unfold budget; omega

theorem polynomial {n m} (D : Bars n m) (cubic : DegreeThree D) :
    (run D).cost ≤ 1000000000*(n+1)^4 := by
  have h := (prepare_table_exact D cubic).2
  have hm := edge_count D cubic
  have box := quadratic_grid hm
  have hw : W (bound n m)≤12200*(n+1)^2 := by
    unfold W OutlineCost.word
    have := Nat.log2_le_self (4*(bound n m+40)+8)
    have positive : 1≤(n+1)^2 := Nat.one_le_pow _ _ (by omega)
    omega
  apply h.trans
  calc
    budget n m (W (bound n m)) ≤ budget n (3*n) (12200*(n+1)^2) := by
      unfold budget perOutline bridgesCost
      gcongr
    _ ≤ 1000000000*(n+1)^4 := by
      unfold budget perOutline bridgesCost
      ring_nf
      omega

end MostLikelyDelaunay.RoutePreparation

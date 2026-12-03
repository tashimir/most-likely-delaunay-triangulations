-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.VisibilityOutline
import MostLikelyDelaunay.RouteBoundary

namespace MostLikelyDelaunay.OrthogonalSolid

open BarOutline RouteWalk RouteSimple RouteGeometry
open OrthogonalVisibility VisibilityOutline

def side (up : Bool) : Side := if up then .lower else .upper

def Linked (es : List Corridor) (b : RouteGeometry.Bar) (up : Bool) (a : Arm) : Prop :=
  ∃ e∈es, a=(e.x,mid e) ∧ owner e (side up)=b.level ∧
    b.left+100≤e.x ∧ e.x+100≤b.right ∧ e.low+100≤e.high

private theorem base_stroke (b : RouteGeometry.Bar) (up : Bool) {s t : ℤ}
    (hs : b.left-10≤s ∧ s≤b.right+10) (ht : b.left-10≤t ∧ t≤b.right+10)
    {p : Grid} (hp : p∈stroke (s,base up b.level) (t,base up b.level)) : body b p := by
  have hp := (horizontal ..).mp hp
  cases up <;> simp only [base,Bool.false_eq_true,↓reduceIte] at hp <;> unfold body <;> omega

private theorem detour_strokes (e : Corridor) (up : Bool) {p : Grid} (span : e.low+100≤e.high)
    (hp : let h := owner e (side up)
          let a : Arm := (e.x,mid e)
          p∈stroke (a.1,base up h) (a.1,outer up a) ∨
          p∈stroke (a.1,outer up a) (exitX up a,outer up a) ∨
          p∈stroke (exitX up a,outer up a) (exitX up a,base up h)) :
    arm e (side up) p := by
  have midpoint : e.low+50≤mid e ∧ mid e+50≤e.high := by unfold mid; omega
  rcases hp with hin|hin|hin
  · have := (vertical ..).mp hin
    cases up <;> simp only [base,outer,side,owner,arm,Bool.false_eq_true,↓reduceIte] at * <;> omega
  · have := (horizontal ..).mp hin
    cases up <;> simp only [outer,exitX,side,arm,Bool.false_eq_true,↓reduceIte] at * <;> omega
  · have := (vertical ..).mp hin
    cases up <;> simp only [base,outer,exitX,side,owner,arm,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem chain_solid {es : List Corridor} {b : RouteGeometry.Bar} (up : Bool) (s t : ℤ)
    (as : List Arm) (hs : b.left-10≤s ∧ s≤b.right+10) (ht : b.left-10≤t ∧ t≤b.right+10)
    (links : ∀ a∈as, Linked es b up a) {p : Grid} (hp : p∈chain up b.level s t as) :
    solid es b p := by
  induction as generalizing s with
  | nil => exact Or.inl (base_stroke b up hs ht hp)
  | cons a as ih =>
    obtain ⟨e,he,rfl,own,lo,hi,span⟩ := links a (by simp)
    simp only [chain,List.mem_append] at hp
    rcases hp with horiz|rise|across|fall|rest
    · exact Or.inl (base_stroke b up hs ⟨by omega,by omega⟩ horiz)
    · exact Or.inr ⟨e,he,side up,own,detour_strokes e up span (Or.inl (own.symm ▸ rise))⟩
    · exact Or.inr ⟨e,he,side up,own,detour_strokes e up span (Or.inr (Or.inl across))⟩
    · exact Or.inr ⟨e,he,side up,own,detour_strokes e up span (Or.inr (Or.inr (own.symm ▸ fall)))⟩
    · apply ih (exitX up (e.x,mid e)) _ (fun z hz => links z (.tail _ hz)) rest
      cases up <;> simp only [exitX,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem width_ok {n m} (D : Bars n m) (ok : Clear D) (v : Fin n) : (bar D v).left≤(bar D v).right := by
  have r := Nat.mul_le_mul_left (m+2) (rank_monotone (ok.order v) (OrthogonalVisibility.xs D))
  simp only [bar,OrthogonalVisibility.left,OrthogonalVisibility.right,xbase]
  omega

private theorem linked {n m} (D : Bars n m) (ok : Clear D) (v : Fin n) (up : Bool)
    (a : Arm) (ha : a∈if up then (outline D v).up else (outline D v).down) :
    Linked (List.ofFn (corridor D)) (bar D v) up a := by
  have hspan (e : Fin m) := (chart D ok).span (corridor D e) (List.mem_ofFn.mpr ⟨e,rfl⟩)
  cases up <;> simp only [outline,Bool.false_eq_true,↓reduceIte,List.mem_mergeSort,List.mem_map] at ha
  · obtain ⟨e,he,rfl⟩ := ha
    have eq : D.high e=v := (of_decide_eq_true (List.mem_filter.mp he).2)
    obtain ⟨l,r⟩ := endpoints D ok e v (Or.inr eq.symm)
    exact ⟨corridor D e,List.mem_ofFn.mpr ⟨e,rfl⟩,rfl,by simp [side,owner,corridor,bar,eq],l,r,hspan e⟩
  · obtain ⟨e,he,rfl⟩ := ha
    have eq : D.low e=v := (of_decide_eq_true (List.mem_filter.mp he).2)
    obtain ⟨l,r⟩ := endpoints D ok e v (Or.inl eq.symm)
    exact ⟨corridor D e,List.mem_ofFn.mpr ⟨e,rfl⟩,rfl,by simp [side,owner,corridor,bar,eq],l,r,hspan e⟩

theorem boundary_solid {n m} (D : Bars n m) (ok : Clear D) (v : Fin n) {p : Grid}
    (hp : p∈boundary (outline D v)) : solid (List.ofFn (corridor D)) (bar D v) p := by
  rw [RouteBoundary.parts] at hp
  simp only [List.mem_append] at hp
  let b := bar D v
  have w : b.left≤b.right := width_ok D ok v
  have L : b.left-10≤b.left-10 ∧ b.left-10≤b.right+10 := by omega
  have R : b.left-10≤b.right+10 ∧ b.right+10≤b.right+10 := by omega
  rcases hp with down|right|up|left
  · exact chain_solid false _ _ _ L R (fun a h => linked D ok v false a h) down
  · have z := (vertical ..).mp right
    change p.1=b.right+10 ∧ _ at z
    change _ ∧ ((b.level-10 ≤ p.2 ∧ p.2<b.level+10) ∨ (b.level+10 < p.2 ∧ p.2≤b.level-10)) at z
    apply Or.inl; change body b p; unfold body; omega
  · exact chain_solid true _ _ _ R L (fun a h => linked D ok v true a h) up
  · have z := (vertical ..).mp left
    change p.1=b.left-10 ∧ _ at z
    change _ ∧ ((b.level+10 ≤ p.2 ∧ p.2<b.level-10) ∨ (b.level-10 < p.2 ∧ p.2≤b.level+10)) at z
    apply Or.inl; change body b p; unfold body; omega

theorem tip_chain (up : Bool) (h s t : ℤ) {a : Arm} {as : List Arm} (mem : a∈as) :
    (a.1,outer up a)∈chain up h s t as := by
  induction as generalizing s with
  | nil => simp at mem
  | cons b bs ih =>
    simp only [chain,List.mem_append]
    rcases List.mem_cons.mp mem with rfl|hb
    · right; right; left
      rw [horizontal]
      cases up <;> simp [exitX]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (ih _ hb))))

theorem tip_boundary {n m} (D : Bars n m) (e : Fin m) (s : Side) :
    tip (corridor D e) s∈boundary (outline D (if s=.lower then D.low e else D.high e)) := by
  cases s
  · simp only [↓reduceIte,tip,RouteBoundary.parts,List.mem_append]
    right; right; left
    apply tip_chain true (a:=armOf D e)
    exact List.mem_mergeSort.mpr (List.mem_map.mpr ⟨e,by simp [ends],rfl⟩)
  · simp only [tip,RouteBoundary.parts,List.mem_append]
    left
    apply tip_chain false (a:=armOf D e)
    exact List.mem_mergeSort.mpr (List.mem_map.mpr ⟨e,by simp [ends],rfl⟩)

private theorem west_chain {h s t x : ℤ} {as : List Arm} (hs : x≤s) (ht : t<x)
    (hxs : ∀ a∈as, x≤a.1-20) : (x,h+10)∈chain true h s t as := by
  induction as generalizing s with
  | nil => rw [chain,horizontal]; exact ⟨rfl,Or.inr ⟨ht,hs⟩⟩
  | cons a as ih =>
    simp only [chain,List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (ih (hxs a (by simp)) (fun z hz => hxs z (.tail _ hz))))))

theorem designated_strip {n m} (D : Bars n m) (ok : Clear D) (v : Fin n) (k : ℤ)
    (hk : -1≤k ∧ k≤1) :
    let b := bar D v
    (b.left+k,b.level+10)∈boundary (outline D v) ∧
    ∀ e : Fin m, ¬close (bridge (corridor D e)) (b.left+k,b.level+10) := by
  let b := bar D v
  have w : b.left≤b.right := width_ok D ok v
  change (b.left+k,b.level+10)∈boundary (outline D v) ∧ _
  refine ⟨?_,fun e => RouteGeometry.bridge_body (chart D ok) (List.mem_ofFn.mpr ⟨v,rfl⟩)
    (List.mem_ofFn.mpr ⟨e,rfl⟩) (show body b (b.left+k,b.level+10) by change b.left-10≤b.left+k ∧ b.left+k≤b.right+10 ∧ _ ∧ _; exact ⟨by omega,by omega,by dsimp; omega,le_rfl⟩)⟩
  rw [RouteBoundary.parts]
  simp only [List.mem_append]
  right; right; left
  apply west_chain (x:=b.left+k) (h:=b.level) (s:=b.right+10) (t:=b.left-10) (by omega) (by omega)
  intro a ha
  obtain ⟨e,_,rfl,_,lo,_,_⟩ := linked D ok v true a ha
  change b.left+100≤e.x at lo
  change b.left+k≤e.x-20
  omega

end MostLikelyDelaunay.OrthogonalSolid

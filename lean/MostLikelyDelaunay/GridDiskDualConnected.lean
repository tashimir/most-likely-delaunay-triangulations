-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskMeshGraph

namespace MostLikelyDelaunay.GridDiskDualConnected
open GridDiskCycleColours GridDiskWalkColours GridDiskParity SimpleGraph

variable {V E F : Type*}

theorem parity_perm (w : E → Bool) {xs ys : List E} (p : xs.Perm ys) :
    parity w xs=parity w ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [parity,ih]
  | swap x y l => simp only [parity]; cases w x <;> cases w y <;> cases parity w l <;> rfl
  | trans _ _ a b => exact a.trans b

abbrev AdjacentFaces (sides : E → F × F) := Relation.EqvGen (fun x y => ∃ e,sides e=(x,y))

theorem sector_walk {sides : E → F × F} {x y : F} {ls : List E} (fan : Flanks sides x ls y) :
    AdjacentFaces sides x y ∧
    ∀ e∈ls,AdjacentFaces sides x (sides e).1 ∧ AdjacentFaces sides x (sides e).2 := by
  induction ls generalizing x with
  | nil => change x=y at fan; subst y; simp [Relation.EqvGen.refl]
  | cons e ls ih =>
    obtain ⟨z,step,rest⟩ := fan
    have walk : AdjacentFaces sides x z := by
      rcases step with l|r
      · exact .rel _ _ ⟨e,l⟩
      · exact .symm _ _ (.rel _ _ ⟨e,r⟩)
    obtain ⟨tail,all⟩ := ih rest
    refine ⟨.trans _ _ _ walk tail,?_⟩
    intro a h
    rcases List.mem_cons.mp h with rfl|h
    · have refl : AdjacentFaces sides x x := .refl _
      rcases step with eq|eq
      · rw [eq]; exact ⟨refl,walk⟩
      · rw [eq]; exact ⟨walk,refl⟩
    · have p := all a h
      exact ⟨.trans _ _ _ walk p.1,.trans _ _ _ walk p.2⟩

theorem via_stars (G : GraphData V E) (sides : E → F × F) (P : SimpleGraph V) (connected : P.Connected)
    (represented : ∀ a b,P.Adj a b → ∃ e,s(a,b)=s((G.ends e).1,(G.ends e).2))
    (stars : ∀ v,∃ x ls,(G.star v).Perm ls ∧ Flanks sides x ls x)
    (live : ∀ f,∃ e,f=(sides e).1 ∨ f=(sides e).2) :
    ∀ f g, AdjacentFaces sides f g := by
  classical
  choose base ls perm rings using stars
  have meet (v : V) (e : E) (h : e∈G.star v) := (sector_walk (rings v)).2 e ((perm v).mem_iff.1 h)
  have cross {a b : V} (h : P.Adj a b) : AdjacentFaces sides (base a) (base b) := by
    obtain ⟨e,he⟩ := represented a b h
    have incident : e∈G.star a ∧ e∈G.star b := by
      rw [G.atVertex,G.atVertex]
      rcases Sym2.eq_iff.mp he with ⟨aa,bb⟩|⟨aa,bb⟩
      · exact ⟨.inl aa,.inr bb⟩
      · exact ⟨.inr aa,.inl bb⟩
    have u := (meet a e incident.1).1
    have v := (meet b e incident.2).1
    exact .trans _ _ _ u (.symm _ _ v)
  have reach (a b : V) : AdjacentFaces sides (base a) (base b) := by
    obtain ⟨walk⟩ := connected.preconnected a b
    induction walk with
    | nil => exact .refl _
    | cons edge _ ih => exact .trans _ _ _ (cross edge) ih
  have near (f : F) : ∃ v,AdjacentFaces sides (base v) f := by
    obtain ⟨e,x|y⟩ := live f
    · exact ⟨_,x ▸ (meet (G.ends e).1 e ((G.atVertex ..).2 (.inl rfl))).1⟩
    · exact ⟨_,y ▸ (meet (G.ends e).1 e ((G.atVertex ..).2 (.inl rfl))).2⟩
  intro f g
  obtain ⟨a,fa⟩ := near f
  obtain ⟨b,gb⟩ := near g
  exact .trans _ _ _ (.symm _ _ fa) (.trans _ _ _ (reach a b) gb)

end MostLikelyDelaunay.GridDiskDualConnected

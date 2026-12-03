-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ClassesMachine

namespace MostLikelyDelaunay.Classes
open FairCoins
abbrev Language := Set Word

def Half {n : ℕ} (event : Tape n→Prop) : Prop := 2^n≤2*count event

theorem half_of_twoThirds {n : ℕ} {event : Tape n→Prop} (h : TwoThirds event) : Half event := by
  unfold Half TwoThirds at *
  omega

theorem Half.exists_tape {n : ℕ} {event : Tape n→Prop} (h : Half event) : ∃ t,event t := by
  classical
  by_contra! miss
  have z : count event=0:=by simp [count,miss]
  have pos : 0<(2:ℕ)^n:=by positivity
  unfold Half at h
  omega

variable {X : Type} {size : X→ℕ}

def RecognizesNP {Y : Type} {s : Y→ℕ} (p : Kernel Y s) (L : Set Y) : Prop :=
  ∀ x,x∈L ↔ ∃ t,p.accept x t=true

def RecognizesRP {Y : Type} {s : Y→ℕ} (p : Kernel Y s) (L : Set Y) : Prop :=
  (∀ x,x∉L → ∀ t,p.accept x t=false) ∧
  (∀ x,x∈L → Half (fun t=>p.accept x t=true))

def NP (B : Basis X size) : Set Language := {L | ∃ p : Program B,RecognizesNP p.eval L}
def RP (B : Basis X size) : Set Language := {L | ∃ p : Program B,RecognizesRP p.eval L}

theorem rp_subset_np (B : Basis X size) : RP B ⊆ NP B := by
  rintro L ⟨p,never,often⟩
  refine ⟨p,fun x=>⟨fun yes=>(often x yes).exists_tape,?_⟩⟩
  rintro ⟨t,h⟩
  by_contra no
  exact Bool.noConfusion ((never x no t).symm.trans h)

theorem RecognizesRP.pullback {U Y : Type} {u : U→ℕ} {y : Y→ℕ} {p : Kernel Y y}
    {L : Set Y} (h : RecognizesRP p L) (f : Transform U u Y y) :
    RecognizesRP (p.pullback f) {a | (f.run a).val∈L} :=
  ⟨fun x no t=>h.1 (f.run x).val no t,fun x yes=>h.2 (f.run x).val yes⟩

theorem rp_closed (B : Basis X size) {L : Language} (h : L∈RP B) (r : B.WordMapCode) :
    {x | ((B.toWord r).run x).val ∈ L} ∈ RP B := by
  obtain ⟨p,ok⟩:=h
  exact ⟨.compose r p,ok.pullback _⟩

def Hard (B : Basis X size) (yes : X→Prop) : Prop :=
  ∀ L∈NP B,∃ r : B.MapCode,∀ x,x∈L ↔ yes (((B.toGraph r).run x).val)

theorem np_subset_rp (B : Basis X size) (yes : X→Prop) (hard : Hard B yes)
    (source : B.GraphCode) (valid : RecognizesRP (B.graph source) {x | yes x}) : NP B ⊆ RP B := by
  intro L hn
  obtain ⟨r,exactly⟩:=hard L hn
  have good:=valid.pullback (B.toGraph r)
  refine ⟨.graph r source,?_,?_⟩
  · intro x no t
    exact good.1 x (fun h=>no ((exactly x).2 h)) t
  · intro x hy
    exact good.2 x ((exactly x).1 hy)

theorem collapse (B : Basis X size) (yes : X→Prop) (hard : Hard B yes) (source : B.GraphCode)
    (never : ∀ x,¬yes x → ∀ t,(B.graph source).accept x t=false)
    (often : ∀ x,yes x → TwoThirds (fun t=>(B.graph source).accept x t=true)) :
    NP B = RP B := Set.Subset.antisymm (np_subset_rp B yes hard source
      ⟨never, fun x h=>half_of_twoThirds (often x h)⟩) (rp_subset_np B)

end MostLikelyDelaunay.Classes

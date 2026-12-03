-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskArcCut

namespace MostLikelyDelaunay.GridDiskNonalternating
open GridDiskCycleColours GridDiskWalkColours GridDiskBoundaryCut GridDiskArcCut BitGridInputBoundary

variable {V : Type} {E F : Type*} [DecidableEq V] [DecidableEq E]
def succIndex (B i : ℕ) := if i=B then 0 else i+1

def Ends (G : GraphData V E) (e : E) (u v : V) :=
  G.ends e=(u,v) ∨ G.ends e=(v,u)

omit [DecidableEq V] [DecidableEq E] in
theorem ends_identify (G : GraphData V E) {e : E} {u v a b : V} (h : Ends G e u v) (k : Ends G e a b) :
    (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
  rcases h with h|h <;> rcases k with k|k <;> have t := Prod.mk.inj (h.symm.trans k) <;> tauto

omit [DecidableEq V] [DecidableEq E] in
theorem in_star_iff (G : GraphData V E) {e : E} {a b : V} (h : Ends G e a b) (v : V) :
    e∈G.star v ↔ v=a ∨ v=b := by
  rw [G.atVertex]
  rcases h with h|h
  · rw [h]
  · rw [h]; exact or_comm

def SectorAt (G : GraphData V E) (sides : E → F × F) (outer : F) (v : ℕ → V)
    (edge : ℕ → E) (i : ℕ) :=
  ∃ x y ls,SideOf sides (edge (i-1)) outer x ∧ Flanks sides x ls y ∧
    ∀ e,e∈ls ↔ e∈G.star (v i) ∧ e≠edge (i-1) ∧ e≠edge i

theorem no_cross (G : GraphData V E) (sides : E → F × F) (outer : F)
    (fill : ∀ {v es},Trail G v es v → ∃ f,jump sides f=mark es)
    (B : ℕ) (v : ℕ → V) (edge : ℕ → E)
    (inj : ∀ i≤B,∀ j≤B,v i=v j → i=j)
    (step : ∀ i≤B,Ends G (edge i) (v i) (v (succIndex B i)))
    (chart : ∀ i : ℕ, (0 < i) → i≤B → SectorAt G sides outer v edge i) :
    NoCross (fun i : Fin (B+1) => v i.val) (fun u z => ∃ e,Ends G e u z) := by
  have st (i : ℕ) (h : i<B) : Ends G (edge i) (v i) (v (i+1)) := by
    simpa [succIndex,h.ne] using step i h.le
  have uniq (i : ℕ) (ib : i<B) (j : ℕ) (jb : j<B) (eq : edge i=edge j) : i=j := by
    rcases ends_identify G (st i ib) (eq ▸ st j jb) with ⟨x,_⟩|⟨x,y⟩
    · exact inj _ ib.le _ jb.le x
    · have := inj _ ib.le _ (by omega) x
      have := inj _ (by omega) _ jb.le y
      omega
  have chord {u w : ℕ} (gap : u+1<w) (wb : w≤B) (noWrap : u≠0 ∨ w≠B)
      {e : E} (orig : Ends G e (v u) (v w)) (j : ℕ) (jb : j≤B) : e≠edge j := by
    intro same
    have other := same ▸ orig
    have upper : succIndex B j≤B := by unfold succIndex; split <;> omega
    rcases ends_identify G other (step j jb) with ⟨x,y⟩|⟨x,y⟩
    all_goals
      have a := inj _ (by omega) _ (by first | exact jb | exact upper) x
      have b := inj _ wb _ (by first | exact jb | exact upper) y
      by_cases last : j=B <;> simp only [succIndex,last,ite_true,ite_false] at a b <;> omega
  intro a b c d hab hbc hcd ⟨ac,hac⟩ ⟨bd,hbd⟩
  have ab : a.val<b.val := hab
  have bc : b.val<c.val := hbc
  have cd : c.val<d.val := hcd
  have last : d.val≤B := by omega
  obtain ⟨x,u,left,lb,lf,lmem⟩ := chart b.val (by omega) (by omega)
  obtain ⟨y,w,right,rd,rf,rmem⟩ := chart d.val (by omega) last
  have apart (i : ℕ) (pos : 0 < i) (hi : i≤B) (ia : i≠a.val) (ic : i≠c.val)
      (e : E) (hit : e∈G.star (v i)) (lo : e≠edge (i-1)) (up : e≠edge i) :
      e≠ac ∧ ∀ j<B,e≠edge j := by
    constructor
    · rintro rfl
      rcases (in_star_iff G hac _).1 hit with yes|yes
      · exact ia (inj _ hi _ (by omega) yes)
      · exact ic (inj _ hi _ (by omega) yes)
    · intro j hj eq
      subst e
      rcases (in_star_iff G (st j hj) _).1 hit with yes|yes
      · exact up (congrArg edge (inj _ hi _ hj.le yes).symm)
      · have := inj _ hi _ (by omega) yes
        exact lo (congrArg edge (by omega))
  have clear : ∀ e∈left++right,e≠ac ∧ ∀ j<B,e≠edge j := by
    intro e h
    rcases List.mem_append.mp h with l|r
    · obtain ⟨inc,lo,up⟩ := (lmem e).1 l
      exact apart b.val (by omega) (by omega) (by omega) (by omega) e inc lo up
    · obtain ⟨inc,lo,up⟩ := (rmem e).1 r
      exact apart d.val (by omega) last (by omega) (by omega) e inc lo up
  have interior := chord (u:=b.val) (w:=d.val) (by omega) last (.inl (by omega)) hbd
  apply interleaved_impossible G sides fill v edge B a b c d ab bc cd last (fun j hb => ⟨st j hb,fun eq => by have := inj j hb.le (j+1) (by omega) eq; omega⟩) uniq ac bd
    hac.symm (fun eq => by have := inj c.val (by omega) a.val (by omega) eq; omega)
    (fun j hj => (chord (u:=a.val) (w:=c.val) (by omega) (by omega) (.inr (by omega)) hac j hj.le).symm)
    outer x y u w left right lb rd lf rf clear
  · exact (lmem bd).2 ⟨(in_star_iff G hbd _).2 (.inl rfl),interior _ (by omega),interior _ (by omega)⟩
  · exact (rmem bd).2 ⟨(in_star_iff G hbd _).2 (.inr rfl),interior _ (by omega),interior _ last⟩

end MostLikelyDelaunay.GridDiskNonalternating

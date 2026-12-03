-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridRecoveredMap
import MostLikelyDelaunay.GridDiskResidualMesh
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace MostLikelyDelaunay.GridCollarCells

open GridTriangularCollar Node Side

variable {D V F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq F] (M : MapData D V F)

def edge (t : D × Side) : Finset (Node V D F) := {start M t,start M (next t)}

def triangle : D × Fin 3 → Finset (Node V D F)
  | (d,k) =>
    if k=0 then {old (M.tail d),old (M.tail (M.rev d)),corner d}
    else if k=1 then {old (M.tail (M.rev d)),corner d,corner (M.step d)}
    else {hub (M.face d),corner d,corner (M.step d)}

def kind : Side → Fin 3
  | ab | bc | ca => 0
  | ac' | c'c | cb => 1
  | hc | cc' | c'h => 2

def physical (t : D × Side) := triangle M (t.1,kind t.2)

theorem physical_eq (t : D × Side) :
    physical M t={start M t,start M (next t),start M (next (next t))} := by
  obtain ⟨d,s⟩:=t
  cases s <;> ext u <;> simp [physical,triangle,kind,start,next,turn,Finset.mem_insert,Finset.mem_singleton] <;> tauto

theorem triangle_size (k : D × Fin 3) : (triangle M k).card=3 := by
  obtain ⟨d,k⟩:=k
  have no : d≠M.step d := fun e => M.face_long d (by rw [←e,←e])
  fin_cases k <;> simp [triangle,M.proper,no]

theorem triangle_identifies : Function.Injective (triangle M) := by
  rintro ⟨d,i⟩ ⟨e,j⟩ eq
  have contains (t : Node V D F) := Finset.ext_iff.mp eq t
  have h1:=contains (.corner d)
  have h2:=contains (.corner e)
  have h3:=contains (.corner (M.step d))
  have h4:=contains (.corner (M.step e))
  have h5:=contains (.old (M.tail d))
  have h6:=contains (.old (M.tail (M.rev d)))
  have h7:=contains (.old (M.tail e))
  have h8:=contains (.old (M.tail (M.rev e)))
  have h9:=contains (.hub (M.face d))
  have h10:=contains (.hub (M.face e))
  obtain long:=M.face_long d
  obtain long':=M.face_long e
  obtain proper:=M.proper d
  obtain proper':=M.proper e
  fin_cases i <;> fin_cases j <;>
    simp only [triangle,Fin.isValue,Fin.zero_eta,Fin.reduceEq,ite_true,ite_false,Finset.mem_insert,
      Finset.mem_singleton,Node.corner.injEq,Node.old.injEq,reduceCtorEq] at * <;> grind

theorem triangle_orbits (p q : D × Side) : physical M p=physical M q ↔
    q=p ∨ q=next p ∨ q=next (next p) := by
  obtain ⟨d,s⟩:=p
  obtain ⟨e,t⟩:=q
  rw [physical,physical,Function.Injective.eq_iff (triangle_identifies M)]
  cases s <;> cases t <;> simp [next,turn,kind,eq_comm]

theorem edge_size (p : D × Side) : (edge M p).card=2 := by
  simp [edge,face_vertices_distinct M]

theorem opposite_edge (p : D × Side) : edge M (opposite M p)=edge M p := by
  have right := twin_reverses M (opposite M p)
  rw [twin_involutive] at right
  simp [edge,twin_reverses,←right,Finset.pair_comm]

theorem edge_orbits (simple : ∀ d e, M.tail d=M.tail e → M.tail (M.rev d)=M.tail (M.rev e) → d=e)
    (p q : D × Side) : edge M p=edge M q ↔ q=p ∨ q=opposite M p := by
  constructor
  · intro eq
    have ls := Finset.ext_iff.mp eq (start M q)
    have rs := Finset.ext_iff.mp eq (start M (next q))
    have distinct := face_vertices_distinct M q
    simp [edge] at ls rs
    have right := twin_reverses M (opposite M p)
    rw [twin_involutive] at right
    rcases ls with l|l <;> rcases rs with h|h
    · exact (distinct (l.trans h.symm)).elim
    · exact .inl (simple_darts M simple _ _ l h)
    · exact .inr (simple_darts M simple _ _ (l.trans (twin_reverses M p).symm) (h.trans right))
    · exact (distinct (l.trans h.symm)).elim
  · rintro (rfl|rfl)
    · rfl
    · exact (opposite_edge M p).symm

instance sideFinite : Fintype Side := Fintype.ofList sides side_count.2.2

theorem side_card : Fintype.card Side=9 := by decide

variable [Fintype D]

def triangles : Finset (Finset (Node V D F)) := Finset.univ.image (triangle M)
def edges : Finset (Finset (Node V D F)) := Finset.univ.image (edge M)

theorem triangle_count : (triangles M).card=3*Fintype.card D := by
  rw [triangles,Finset.card_image_of_injective _ (triangle_identifies M)]
  simp [mul_comm]

theorem edge_count (simple : ∀ d e, M.tail d=M.tail e → M.tail (M.rev d)=M.tail (M.rev e) → d=e) :
    2*(edges M).card=9*Fintype.card D := by
  classical
  have fiber (f) (mem : f∈edges M) : (Finset.univ.filter (fun p => edge M p=f)).card=2 := by
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp mem
    have ne : p≠opposite M p := by
      intro h
      exact face_vertices_distinct M p (by simpa only [←h] using twin_reverses M p)
    have eq : (Finset.univ.filter (fun q => edge M q=edge M p))={p,opposite M p} := by
      ext q
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      exact eq_comm.trans (edge_orbits M simple p q)
    rw [eq,Finset.card_pair ne]
  have all : (Finset.univ.filter (fun p => edge M p∈edges M))=(Finset.univ : Finset (D×Side)) := by
    ext p; simp [edges]
  have count:=Finset.sum_card_fiberwise_eq_card_filter Finset.univ (edges M) (edge M)
  rw [all] at count
  simpa [Finset.sum_congr rfl fiber,side_card,mul_comm] using count

end MostLikelyDelaunay.GridCollarCells

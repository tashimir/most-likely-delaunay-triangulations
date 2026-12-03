-- Supports "Coordinates for the cycles and bridges" in the paper.
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace MostLikelyDelaunay.GridTriangularCollar

structure MapData (D V F : Type*) where
  tail : D → V
  face : D → F
  rev : D ≃ D
  step : D ≃ D
  reverse_reverse : ∀ d, rev (rev d) = d
  next_tail : ∀ d, tail (step d) = tail (rev d)
  next_face : ∀ d, face (step d) = face d
  proper : ∀ d, tail d ≠ tail (rev d)
  face_long : ∀ d, step (step d) ≠ d

inductive Node (V D F : Type*)
  | old : V → Node V D F
  | corner : D → Node V D F
  | hub : F → Node V D F
  deriving DecidableEq

inductive Side
  | ab | bc | ca | ac' | c'c | cb | hc | cc' | c'h
  deriving DecidableEq

variable {D V F : Type*} (M : MapData D V F)
open Side Node

def turn : Side → Side
  | ab => bc | bc => ca | ca => ab
  | ac' => c'c | c'c => cb | cb => ac'
  | hc => cc' | cc' => c'h | c'h => hc

def start : D × Side → Node V D F
  | (d,ab) => old (M.tail d)
  | (d,ac') => old (M.tail (M.rev d))
  | (d,bc) => old (M.tail (M.rev d))
  | (d,ca) | (d,cb) | (d,cc') => corner d
  | (d,c'c) | (d,c'h) => corner (M.step d)
  | (d,hc) => hub (M.face d)

def opposite : D × Side → D × Side
  | (d,ab) => (M.rev d,ab)
  | (d,bc) => (d,cb)
  | (d,ca) => (M.step.symm d,ac')
  | (d,ac') => (M.step d,ca)
  | (d,c'c) => (d,cc')
  | (d,cb) => (d,bc)
  | (d,hc) => (M.step.symm d,c'h)
  | (d,cc') => (d,c'c)
  | (d,c'h) => (M.step d,hc)

def next (p : D × Side) : D × Side := (p.1, turn p.2)

theorem face_three (p : D × Side) : next (next (next p)) = p := by
  obtain ⟨d,s⟩ := p
  cases s <;> rfl

theorem twin_involutive (p : D × Side) : opposite M (opposite M p) = p := by
  obtain ⟨d,s⟩ := p
  cases s <;> simp [opposite,M.reverse_reverse]

theorem twin_reverses (p : D × Side) : start M (opposite M p) = start M (next p) := by
  obtain ⟨d,s⟩ := p
  have old := M.next_tail (M.step.symm d)
  have face := M.next_face (M.step.symm d)
  cases s <;> simp_all [start,opposite,next,turn,M.next_face]

theorem face_vertices_distinct (p : D × Side) : start M p ≠ start M (next p) := by
  obtain ⟨d,s⟩ := p
  have h : M.step d ≠ d := fun e => M.face_long d (by rw [e,e])
  cases s <;> simp [start,next,turn,M.proper,h,h.symm]

theorem old_edge (d : D) :
    start M (d,ab) = old (M.tail d) ∧ start M (next (d,ab)) = old (M.tail (M.rev d)) := by
  constructor <;> rfl

def sides : List Side := [ab, bc, ca, ac', c'c, cb, hc, cc', c'h]

theorem side_count : sides.Nodup ∧ sides.length=9 ∧ ∀ s : Side, s ∈ sides := by
  refine ⟨by decide, rfl, ?_⟩
  intro s
  cases s <;> decide

def around (p : D × Side) := next (opposite M p)

theorem old_rotation (d : D) : around M (around M (around M (d,ab))) =
    (M.step (M.rev d),ab) := rfl

theorem corner_rotation (d : D) :
    ((around M)^[5]) (d,ca) = (d,ca) := by
  simp [Function.iterate_succ_apply',around,opposite,next,turn]

theorem hub_rotation (d : D) : around M (d,hc) = (M.step.symm d,hc) := rfl

theorem euler_count (v e f darts : ℤ) :
    (v+darts+f) - (e+4*darts) + 3*darts = v-e+f := by omega

theorem simple_darts
    (simple : ∀ d e, M.tail d=M.tail e → M.tail (M.rev d)=M.tail (M.rev e) → d=e)
    (p q : D × Side) (hs : start M p=start M q) (ht : start M (next p)=start M (next q)) :
    p=q := by
  obtain ⟨d,s⟩ := p
  obtain ⟨e,t⟩ := q
  cases s <;> cases t <;> simp_all only [start,next,turn,Node.old.injEq,
    Node.corner.injEq,Node.hub.injEq,reduceCtorEq,Prod.mk.injEq,and_true,and_false]
  all_goals first
    | exact simple _ _ hs ht
    | exact M.step.injective hs
    | exact M.step.injective ht
    | solve | grind [M.proper,M.face_long,M.next_tail,Equiv.injective]

end MostLikelyDelaunay.GridTriangularCollar

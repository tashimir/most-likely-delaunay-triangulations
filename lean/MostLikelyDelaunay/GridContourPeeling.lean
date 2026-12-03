-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.BitGridInputShelling

namespace MostLikelyDelaunay.GridContourPeeling

open GridInsertion BitGridInputRestore

variable {V : Type} [DecidableEq V]

structure Frame (V : Type) where
  before : List V
  left : V
  centre : V
  right : V
  after : List V

def Frame.outline (s : Frame V) :=
  (s.before++[s.left])++(s.centre::s.right::s.after)

def framesFrom (pre : List V) : List V → List (Frame V)
  | a::v::b::rest => ⟨pre,a,v,b,rest⟩ :: framesFrom (pre++[a]) (v::b::rest)
  | _ => []

omit [DecidableEq V] in
theorem frames_sound (pre xs : List V) {s : Frame V} (h : s∈framesFrom pre xs) :
    s.outline=pre++xs := by
  induction pre,xs using framesFrom.induct with
  | case1 pre a v b rest ih =>
    rcases List.mem_cons.mp h with rfl|k
    · simp [Frame.outline]
    · simpa using ih k
  | case2 => simp [framesFrom] at h

def middle (l r : V) (ns : List V) : Option (List V) := do
  let atL := (ns++ns).dropWhile (fun v => v != l)
  if atL.isEmpty then none else
    let rest := atL.drop 1
    if r∈rest then some (rest.takeWhile (fun v => v != r)) else none

def candidate (s : Frame V) (ns : List V) : Option (List V) :=
  [ns,ns.reverse].findSome? fun order => do
    let mid ← middle s.left s.right order
    if s.left∈ns ∧ s.right∈ns ∧ mid.Nodup ∧
      (∀ w∈mid, w∉s.outline) ∧ (∀ w∈ns, w∈s.left::(mid++[s.right]))
    then some mid else none

structure Record (V : Type) where
  seen : List V
  edges : List (V × V)
  steps : List (Step V)

structure Certified (a b : V) (outline : List V) extends Record V where
  sound : Shelling a b seen outline edges steps

def peel (a b : V) (rotation : V → List V) : ℕ → (active outline : List V) →
    Option (Certified a b outline)
  | fuel,active,outline => do
    if ends : outline=[a,b] then
      if ∀ w ∈ active, w=a ∨ w=b then
        return ⟨⟨[a,b],[(a,b)],[]⟩,by rw [ends]; exact Shelling.base⟩
      else none
    else
      match fuel with
      | 0 => none
      | k+1 =>
        let choices := framesFrom [] outline
        let select (s : Frame V) := (candidate s ((rotation s.centre).filter (fun u => decide (u∈active)))).map (fun mid => (s,mid))
        let (s,mid) ← choices.findSome? select
        let peers := (rotation s.centre).filter (fun u => decide (u∈active))
        if ho : s.outline=outline then
          if inn : ∀ u ∈ peers, u∈s.left::(mid++[s.right]) then
            let small := (s.before++[s.left])++(mid++s.right::s.after)
            let tail ← peel a b rotation k (active.erase s.centre) small
            if fresh : s.centre∉tail.seen then
              let witness := Shelling.reinsert tail.sound fresh inn
              return ⟨⟨s.centre::tail.seen, tail.edges++peers.map (fun u => (s.centre,u)),
                tail.steps++[⟨s.centre,s.left,s.right⟩]⟩,ho ▸ witness⟩
            else none
          else none
        else none

theorem successful_removals {a b : V} {rotation : V → List V} {fuel active outline}
    {out : Certified a b outline} (_ok : peel a b rotation fuel active outline=some out) :
    Shelling a b out.seen outline out.edges out.steps := out.sound

end MostLikelyDelaunay.GridContourPeeling

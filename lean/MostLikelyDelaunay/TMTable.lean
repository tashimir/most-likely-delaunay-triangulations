-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.WordMachine

namespace MostLikelyDelaunay.TMTable
open WordMachine

abbrev State (s : ℕ) := Fin (s+1)
abbrev Key (s : ℕ) := State s × Cell × Cell × Cell

structure Action (s : ℕ) where
  next : State s
  x : Edit
  r : Edit
  w : Edit
  emit : Cell

abbrev Control (s : ℕ) := Key s → Option (Action s)

def key {s} (c : Config s) : Key s := (c.state,c.x.head,c.r.head,c.w.head)
def rowKey {s} (i : Rule s) : Key s := (i.state,i.readX,i.readR,i.readW)
def pack {s} (k : Key s) (a : Action s) : Rule s :=
  ⟨k.1,k.2.1,k.2.2.1,k.2.2.2,a.next,a.x,a.r,a.w,a.emit⟩

def alphabet : List Cell := [none,some false,some true]
def keys (s : ℕ) : List (Key s) := do
  let q ← List.finRange (s+1)
  let x ← alphabet
  let r ← alphabet
  let w ← alphabet
  return (q,x,r,w)

private theorem mem_alpha (b : Cell) : b∈alphabet := by
  cases b with
  | none=>decide
  | some b=>cases b <;> decide

theorem mem_keys {s} (k : Key s) : k∈keys s := by
  obtain ⟨q,x,r,w⟩:=k
  exact List.mem_flatMap.mpr ⟨q,List.mem_finRange q,List.mem_flatMap.mpr
    ⟨x,mem_alpha x,List.mem_flatMap.mpr ⟨r,mem_alpha r,List.mem_flatMap.mpr
      ⟨w,mem_alpha w,List.mem_singleton_self _⟩⟩⟩⟩

def rows {s} (g : Control s) := (keys s).filterMap (fun k=>(g k).map (pack k))

def compile {s} (g : Control s) (d : ℕ) : Machine := ⟨s,rows g,d⟩

private theorem match_iff {s} (c : Config s) (i : Rule s) :
    c.matches i=true ↔ key c=rowKey i := by
  simp [Config.matches,key,rowKey,and_assoc]

private theorem mem_row_iff {s} (g : Control s) (i : Rule s) :
    i∈rows g ↔ ∃ a,g (rowKey i)=some a ∧ i=pack (rowKey i) a := by
  constructor
  · intro hi
    obtain ⟨k,_,h⟩:=List.mem_filterMap.mp hi
    cases e:g k with
    | none=>simp [e] at h
    | some a=>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst i
      exact ⟨a,e,rfl⟩
  · rintro ⟨a,ha,e⟩
    exact List.mem_filterMap.mpr ⟨rowKey i,mem_keys _,by rw [ha,Option.map_some,←e]⟩

theorem lookup {s} (g : Control s) (c : Config s) :
    (rows g).find? c.matches=(g (key c)).map (pack (key c)) := by
  cases found:(rows g).find? c.matches with
  | none=>
    cases h:g (key c) with
    | none=>rfl
    | some a=>
      have hm : pack (key c) a∈rows g := (mem_row_iff ..).2 ⟨a,h,rfl⟩
      exact False.elim ((List.find?_eq_none.mp found) _ hm ((match_iff ..).2 rfl))
  | some i=>
    have m:=(match_iff ..).1 (List.find?_some found)
    obtain ⟨a,h,e⟩:=(mem_row_iff ..).1 (List.mem_of_find?_eq_some found)
    rw [m,h,Option.map_some,←e]

def step {s} (g : Control s) (c : Config s) : Option (Config s) :=
  (g (key c)).map (fun a=>c.next (pack (key c) a))

inductive Runs {s} (g : Control s) : ℕ → Config s → Config s → Prop where
  | done (c : Config s) : Runs g 0 c c
  | more {n c c' z} : step g c=some c' → Runs g n c' z → Runs g (n+1) c z

theorem Runs.append {s} {g : Control s} {a b x y z} (p : Runs g a x y) (q : Runs g b y z) :
    Runs g (a+b) x z := by
  induction p with
  | done=>simpa using q
  | more h _ ih=>rw [Nat.succ_add];exact .more h (ih q)

theorem evaluate_run {s} (g : Control s) (d : ℕ) {n c z} (h : Runs g n c z)
    (stop : g (key z)=none) (fuel : List Unit) (enough : n≤fuel.length) :
    (simulate (compile g d) fuel c).val=z.outRev := by
  induction h generalizing fuel with
  | done c=>
    cases fuel with
    | nil=>rfl
    | cons u us=>simp [simulate,compile,lookup,stop]
  | more h rest ih=>
    rename_i n c c' z
    cases fuel with
    | nil=>simp at enough
    | cons u us=>
      cases eq:g (key c) with
      | none=>simp [step,eq] at h
      | some a=>
        simp only [step,eq,Option.map_some,Option.some.injEq] at h
        subst c'
        simp only [simulate,compile,lookup,eq,Option.map_some]
        exact ih stop us (Nat.le_of_succ_le_succ enough)

theorem run_clock {s} (g : Control s) (d : ℕ) (x r : Word) {n z}
    (h : Runs g n (start (compile g d) x r) z) (stop : g (key z)=none)
    (enough : n≤(x.length+r.length+2)^d) :
    (execute (compile g d) x r).val=z.outRev.reverse := by
  unfold execute
  exact congrArg List.reverse (evaluate_run g d h stop _ (by simpa [clock_length,base,compile] using enough))

end MostLikelyDelaunay.TMTable

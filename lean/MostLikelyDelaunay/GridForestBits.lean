-- Supports "Delaunay hardness for radial laws, the confinement criterion and the Gaussian specialization" in the paper.
import MostLikelyDelaunay.GridForest

namespace MostLikelyDelaunay.GridForestBits

open GridForest BitArithmeticWords

abbrev Word := List Bool

def compare : Word → Word → Meter Bool
  | [],[] => ⟨true,1⟩
  | [],_::_ | _::_,[] => ⟨false,2⟩
  | x::xs,y::ys =>
    if x=y then let r:=compare xs ys; ⟨r.val,r.cost+3⟩ else ⟨false,3⟩

theorem compare_correct (x y : Word) : (compare x y).val=decide (x=y) ∧
    (compare x y).cost≤3*(x.length+1) := by
  induction x generalizing y with
  | nil => cases y <;> simp [compare]
  | cons b xs ih =>
    cases y with
    | nil => simp [compare]; omega
    | cons c ys =>
      by_cases eq : b=c
      · subst c
        obtain ⟨v,t⟩ := ih ys
        simp only [compare,ite_true,v,List.cons.injEq,true_and,List.length_cons]
        omega
      · simp [compare,eq]

def bounded (w : ℕ) (es : Edges Word) := ∀ e∈es, e.1.length≤w ∧ e.2.length≤w

def query : Edges Word → Word → Meter Word
  | [], x => ⟨x,x.length+1⟩
  | (a,b)::rs, x =>
    let r := query rs x
    let c := compare r.val a
    let y := if c.val then b else r.val
    ⟨y,r.cost+c.cost+y.length+3⟩

theorem query_spec (w : ℕ) (rs : Edges Word) (x : Word) (hr : bounded w rs) (hx : x.length≤w) :
    (query rs x).val=representative rs x ∧ (query rs x).val.length≤w ∧
    (query rs x).cost≤(rs.length+1)*(5*w+8) := by
  induction rs with
  | nil => simp [query,representative,hx]; omega
  | cons e rs ih =>
    obtain ⟨a,b⟩ := e
    have ⟨v,s,t⟩ := ih (fun e h => hr e (.tail _ h))
    have h := hr (a,b) (.head _)
    obtain ⟨cv,ct⟩ := compare_correct (query rs x).val a
    dsimp only [query]
    simp only [cv,decide_eq_true_eq]
    constructor
    · simp only [representative,rename,v]
    · have written : (if (query rs x).val=a then b else (query rs x).val).length≤w := by
        split <;> first | exact h.2 | exact s
      refine ⟨written,?_⟩
      change _ ≤ (rs.length+1+1)*(5*w+8)
      rw [Nat.add_mul,Nat.one_mul]
      omega

def run : Edges Word → Meter (Output Word)
  | [] => ⟨⟨[],[],[]⟩,1⟩
  | e::es =>
    let p:=run es
    let a:=query p.val.rules e.1
    let b:=query p.val.rules e.2
    let same:=compare a.val b.val
    let next := if same.val then ⟨p.val.rules,p.val.tree,e::p.val.chords⟩
       else ⟨(a.val,b.val)::p.val.rules,e::p.val.tree,p.val.chords⟩
    ⟨next,p.cost+a.cost+b.cost+same.cost+e.1.length+e.2.length+a.val.length+b.val.length+12⟩

def size : Edges Word → ℕ
  | [] => 1
  | e::es => e.1.length+e.2.length+size es+3

theorem input_bounds (es : Edges Word) : bounded (size es) es ∧ es.length≤size es := by
  induction es with
  | nil => simp [bounded,size]
  | cons e es ih =>
    obtain ⟨inside,len⟩ := ih
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|ht
      · dsimp only [size]; omega
      · have h := inside p ht; dsimp only [size]; omega
    · dsimp only [size,List.length_cons]; omega

theorem run_spec (w : ℕ) (es : Edges Word) (hb : bounded w es) :
    (run es).val = splitEdges es ∧ bounded w (run es).val.rules ∧
    (run es).val.rules.length≤es.length ∧ (run es).cost≤(es.length+1)^2*(20*w+40) := by
  induction es with
  | nil => simp [run,splitEdges,bounded]
  | cons e es ih =>
    obtain ⟨v,h,l,t⟩ := ih (fun a mem => hb a (.tail _ mem))
    have inp := hb e (.head _)
    let p := run es
    let a := query p.val.rules e.1
    let b := query p.val.rules e.2
    obtain ⟨av,aw,atime⟩ := query_spec w p.val.rules e.1 h inp.1
    obtain ⟨bv,bw,btime⟩ := query_spec w p.val.rules e.2 h inp.2
    obtain ⟨cv,ct⟩ := compare_correct a.val b.val
    have rs : p.val.rules.length+1≤es.length+1 := by dsimp only [p]; omega
    have time : p.cost+a.cost+b.cost+(compare a.val b.val).cost+e.1.length+e.2.length+
        a.val.length+b.val.length+12≤(es.length+1+1)^2*(20*w+40) := by
      have inc := Nat.mul_le_mul_right (5*w+8) rs
      dsimp only [p,a,b] at *
      nlinarith only [atime,btime,t,ct,inc,aw,bw,inp.1,inp.2,Nat.zero_le w,Nat.zero_le es.length,
        Nat.zero_le (es.length*w)]
    have val : (run (e::es)).val=splitEdges (e::es) := by
      change (if (compare a.val b.val).val then _ else _)=_
      simp only [cv,decide_eq_true_eq]
      dsimp only [a,b,p]
      rw [av,bv,v]; rfl
    refine ⟨val,?_⟩
    dsimp only [run]
    split
    · exact ⟨h,l.trans (by simp),time⟩
    · refine ⟨?_,by dsimp; omega,time⟩
      intro edge hedge
      rcases List.mem_cons.mp hedge with rfl|old
      · exact ⟨aw,bw⟩
      · exact h _ old

theorem polynomial (es : Edges Word) :
    (run es).val=splitEdges es ∧ (run es).cost≤40*(size es+1)^3 := by
  have hi := input_bounds es
  obtain ⟨v,_,_,t⟩ := run_spec _ es hi.1
  have sq := Nat.pow_le_pow_left (Nat.succ_le_succ hi.2) 2
  refine ⟨v,t.trans ?_⟩
  have h:= Nat.mul_le_mul_right (20*size es+40) sq
  nlinarith only [h,Nat.zero_le ((size es+1)^2*size es)]

end MostLikelyDelaunay.GridForestBits

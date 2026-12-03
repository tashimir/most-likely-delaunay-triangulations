-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.ForestSplitStep

namespace MostLikelyDelaunay.ForestSplitBounds
open CompileStructural GridForest ForestWalk ForestSplitStep
open ForestWalkCore (edge pair_size)

def Fits (enc : Encoding α) (k : ℕ) (es : Edges α) :=
  ∀ e∈es, (enc e.1).length≤k ∧ (enc e.2).length≤k

theorem fits_source (enc : Encoding α) (es : Edges α) : Fits enc (tape enc es).length es := by
  induction es with
  | nil=>simp [Fits]
  | cons h es ih=>
    rw [tape_size]
    intro e mem
    rcases List.mem_cons.mp mem with eq|old
    · subst e;omega
    · obtain ⟨a,b⟩:=ih e old
      omega

theorem tape_width (enc : Encoding α) (k : ℕ) (es : Edges α) (fits : Fits enc k es) :
    (tape enc es).length≤es.length*(6*k+3) := by
  induction es with
  | nil=>simp [tape,CompileLists.pack]
  | cons e es ih=>
    have prev:=ih (fun s m=>fits s (.tail _ m))
    obtain ⟨a,b⟩:=fits e (.head _)
    rw [tape_size,List.length_cons,Nat.add_mul,one_mul];omega

theorem representative_size [DecidableEq α] (enc : Encoding α) (k : ℕ) (es : Edges α)
    (ok : Fits enc k es) (x : α) (small : (enc x).length≤k) :
    (enc (representative es x)).length≤k := by
  induction es with
  | nil=>exact small
  | cons e es ih=>
    rcases e with ⟨a,b⟩
    have prev:=ih (fun s m=>ok s (.tail _ m))
    obtain ⟨_,hb⟩:=ok (a,b) (.head _)
    simp only [representative,rename]
    split <;> assumption

def valid (enc : Encoding α) (k t : ℕ) (p : Output α) := Fits enc k p.rules ∧ Fits enc k p.tree ∧
    Fits enc k p.chords ∧ p.rules.length+p.tree.length+p.chords.length≤2*t

theorem extend (enc : Encoding α) (k : ℕ) (e : α×α) (es : Edges α)
    (he : (enc e.1).length≤k ∧ (enc e.2).length≤k) (old : Fits enc k es) : Fits enc k (e::es) := by
  intro s mem
  rcases List.mem_cons.mp mem with eq|m
  · subst s;exact he
  · exact old s m

theorem split_valid [DecidableEq α] (enc : Encoding α) (k : ℕ) (es : Edges α) (ok : Fits enc k es) :
    valid enc k es.length (splitEdges es) := by
  induction es with
  | nil=>simp [valid,Fits,splitEdges]
  | cons e es ih=>
    obtain ⟨r,t,c,count⟩:=ih (fun s m=>ok s (.tail _ m))
    have he:=ok e (.head _)
    let p:=splitEdges es
    let a:=representative p.rules e.1
    let b:=representative p.rules e.2
    have ab : (enc a).length≤k ∧ (enc b).length≤k:=
      ⟨representative_size enc k p.rules r _ he.1,representative_size enc k p.rules r _ he.2⟩
    change valid enc k (es.length+1) (if a=b then ⟨p.rules,p.tree,e::p.chords⟩ else ⟨(a,b)::p.rules,e::p.tree,p.chords⟩)
    change p.rules.length+p.tree.length+p.chords.length≤2*es.length at count
    split
    · exact ⟨r,t,extend enc k e p.chords he c,by simp;omega⟩
    · exact ⟨extend enc k (a,b) p.rules ab r,extend enc k e p.tree he t,c,by simp;omega⟩

theorem output_length (enc : Encoding α) (k t : ℕ) (p : Output α) (ok : valid enc k t p) :
    (output enc p).length≤4*t*(6*k+3)+2 := by
  obtain ⟨r,tree,c,count⟩:=ok
  have rr:=tape_width enc k p.rules.reverse (fun s m=>r s (List.mem_reverse.mp m))
  rw [List.length_reverse] at rr
  have tt:=tape_width enc k p.tree tree
  have cc:=tape_width enc k p.chords c
  have total:=Nat.mul_le_mul_right (6*k+3) count
  simp only [output,pair_size]
  nlinarith only [rr,tt,cc,total,Nat.zero_le (tape enc p.chords).length]

def empty (α : Type) : Output α := ⟨[],[],[]⟩

theorem folds [DecidableEq α] (es : Edges α) :
    es.foldl advance (empty α)=splitEdges es.reverse := by
  induction es using List.reverseRecOn with
  | nil=>rfl
  | append_singleton es e ih=>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,List.reverse_append]
    rfl

def width := FaceCost.P.times (.k 80) (.times (.plus .var (.k 1)) (.plus .var (.k 1)))

theorem budget [DecidableEq α] (enc : Encoding α) (pre rest : Edges α) :
    (Fold.state (output enc) (edge enc) (pre.foldl advance (empty α)) rest).length≤
    width.atN ((Fold.state (output enc) (edge enc) (empty α) (pre++rest)).length+(pre++rest).length) := by
  let k:=(tape enc (pre++rest)).length
  have all:=fits_source enc (pre++rest)
  have ok : Fits enc k pre.reverse:=fun e m=>all e (List.mem_append_left _ (List.mem_reverse.mp m))
  have cap:=output_length enc k pre.reverse.length _ (split_valid enc k pre.reverse ok)
  rw [List.length_reverse] at cap
  have split : k=(tape enc pre).length+(tape enc rest).length:=by
    simp [k,tape,CompileLists.pack_append]
  have size : (Fold.state (output enc) (edge enc) (empty α) (pre++rest)).length=5+k := by
    rw [Fold.state,pair_size]
    rfl
  rw [folds,Fold.state,pair_size,size,List.length_append]
  change 2*(output enc (splitEdges pre.reverse)).length+1+(tape enc rest).length≤80*((5+k+(pre.length+rest.length)+1)*(5+k+(pre.length+rest.length)+1))
  nlinarith only [cap,split,Nat.zero_le (tape enc pre).length,Nat.zero_le (pre.length^2),
    Nat.zero_le (rest.length^2),Nat.zero_le (k^2),Nat.zero_le (k*pre.length),
    Nat.zero_le (k*rest.length),Nat.zero_le (pre.length*rest.length)]

end MostLikelyDelaunay.ForestSplitBounds

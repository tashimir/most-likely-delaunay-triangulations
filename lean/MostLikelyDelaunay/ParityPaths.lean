-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.EliminationRows
import MostLikelyDelaunay.TMRegisterScan
import MostLikelyDelaunay.Bootstrap
import MostLikelyDelaunay.PlaneEmbeddingMatrixBits

namespace MostLikelyDelaunay.ParityPaths
open WordMachine Stacks StackTape TMTable
open TMRegisterScan (record)
open PlaneEmbeddingTree PlaneEmbeddingXor
open EliminationRows (wire)

def index : (n : ℕ) → Fin n → Word
  | n+1,i=>Fin.cases (true::List.replicate n false) (fun j=>false::index n j) i

private theorem index_size (n : ℕ) (i : Fin n) : (index n i).length=n := by
  induction n with
  | zero=>exact i.elim0
  | succ n ih=>cases i using Fin.cases <;> simp [index,ih]

private theorem flat (n : ℕ) (c : Bool) : wire n (constant n c)=List.replicate n false++[c] := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [wire,constant,ih,List.replicate_succ,List.cons_append]

private theorem lit (n : ℕ) (v : Fin n) (c : Bool) : wire n (literal n v c)=index n v++[c] := by
  induction n with
  | zero=>exact v.elim0
  | succ n ih=>
    cases v using Fin.cases with
    | zero=>exact congrArg (true::·) (flat n c)
    | succ j=>exact congrArg (false::·) (ih j)

private theorem zeros (n : ℕ) : wire n (zero n)=List.replicate n false++[false] := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [zero,wire,ih,List.replicate_succ,List.cons_append]

def branch (d : Bool) (label tail : Word) := true::d::(record label++tail)

def path : (t : PlaneEmbeddingTree.Tree n) → Leaf t → Word
  | .leaf,_=>false::List.replicate n false
  | .fork v l _,.inl a=>branch false (index n v) (path l a)
  | .fork v _ r,.inr b=>branch true (index n v) (path r b)

private theorem tree_positive (t : PlaneEmbeddingTree.Tree n) : 0<PlaneEmbeddingTree.size t := by
  induction t <;> simp only [PlaneEmbeddingTree.size] <;> omega

theorem path_width (t : PlaneEmbeddingTree.Tree n) (a : Leaf t) :
    n+1≤(path t a).length ∧ (path t a).length≤(2*n+4)*PlaneEmbeddingTree.size t := by
  induction t with
  | leaf=>simp only [path,PlaneEmbeddingTree.size,List.length_cons,List.length_replicate,Nat.mul_one];omega
  | fork v l r hl hr=>
    have bl:=Nat.mul_le_mul_left (2*n+4) (tree_positive l)
    have br:=Nat.mul_le_mul_left (2*n+4) (tree_positive r)
    simp only [Nat.mul_one] at bl br
    cases a with
    | inl a=>
      have h:=hl a
      simp only [path,branch,List.length_cons,List.length_append,Bootstrap.record_size,index_size,PlaneEmbeddingTree.size,Nat.mul_add]
      omega
    | inr a=>
      have h:=hr a
      simp only [path,branch,List.length_cons,List.length_append,Bootstrap.record_size,index_size,PlaneEmbeddingTree.size,Nat.mul_add]
      omega

def search : Code 9 := fun (q,x,r,_) => match q.val with
  | 0=>x.map fun fork=>⟨if fork then 1 else 8,.pop,.pop,.keep,none⟩
  | 1=>do let a←x; let b←r
          return ⟨if a=b then 2 else if a then 4 else 6,.pop,.pop,.keep,none⟩
  | 2=>x.map fun tag=>⟨if tag then 3 else 0,.pop,.pop,.keep,none⟩
  | 3=>some ⟨2,.pop,.pop,.keep,none⟩
  | 4=>x.map fun tag=>⟨if tag then 5 else 9,.pop,.keep,.keep,if tag then none else some false⟩
  | 5=>x.map fun bit=>⟨4,.pop,.keep,.keep,some bit⟩
  | 6=>x.map fun tag=>⟨if tag then 7 else 9,.pop,.keep,.keep,if tag then none else some true⟩
  | 7=>x.map fun bit=>⟨6,.pop,.keep,.keep,some bit⟩
  | 8=>match x with
    | none=>some ⟨9,.keep,.keep,.keep,some false⟩
    | some b=>some ⟨8,.pop,.keep,.keep,some b⟩
  | _=>none

private def f (q : State 9) (x r o : Word) : Frame 9 := ⟨q,x,r,[],o⟩

private theorem join {a b c t u} (one : Steps search t a b) (two : Steps search u b c) :
    Steps search (t+u) a c := by
  induction one with
  | done=>simpa only [Nat.zero_add] using two
  | more h _ ih=>rw [Nat.succ_add];exact .more h (ih two)

private theorem scan_label (v x r o : Word) : Steps search (record v).length
    (f 2 (record v++x) (record v++r) o) (f 0 x r o) := by
  induction v with
  | nil=>exact .more rfl (.done _)
  | cons a l ih=>exact .more rfl (.more rfl ih)

private def choose (c : Bool) : State 9 := if c then 6 else 4
private def payload (c : Bool) : State 9 := if c then 7 else 5

private theorem emit_label (v x r o : Word) (c : Bool) : Steps search (record v).length
    (f (choose c) (record v++x) r o) (f 9 x r ((v++[c]).reverse++o)) := by
  induction v generalizing o with
  | nil=>cases c <;> exact .more rfl (.done _)
  | cons a l ih=>
    have go:=Steps.more (g:=search) (f:=f (choose c) (record (a::l)++x) r o)
      (i:=⟨payload c,.pop,.keep,.keep,none⟩) (by cases c <;> rfl)
      (Steps.more (i:=⟨choose c,.pop,.keep,.keep,some a⟩)
        (by cases c <;> rfl) (ih (a::o)))
    simpa only [record,List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append] using go

private theorem same_leaf (u r o : Word) : Steps search (u.length+1)
    (f 8 u r o) (f 9 [] r ((u++[false]).reverse++o)) := by
  induction u generalizing o with
  | nil=>exact .more rfl (.done _)
  | cons b l ih=>
    have go:=Steps.more (g:=search) (f:=f 8 (b::l) r o) (i:=⟨8,.pop,.keep,.keep,some b⟩) rfl (ih (b::o))
    simpa only [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append] using go

private theorem descend (d : Bool) (v x r : Word) : Steps search ((record v).length+2)
    (f 0 (branch d v x) (branch d v r) []) (f 0 x r []) := by
  exact .more (i:=⟨1,.pop,.pop,.keep,none⟩) rfl
    (.more (i:=⟨2,.pop,.pop,.keep,none⟩) (by cases d <;> rfl) (scan_label v x r []))

private theorem split (d : Bool) (v x r : Word) : Steps search ((record v).length+2)
    (f 0 (branch d v x) (branch (!d) v r) []) (f 9 x (record v++r) ((v++[!d]).reverse++[])) := by
  apply Steps.more (i:=⟨1,.pop,.pop,.keep,none⟩) rfl
  exact .more (i:=⟨choose (!d),.pop,.pop,.keep,none⟩) (by cases d <;> rfl) (emit_label v x (record v++r) [] (!d))

private theorem run_path (t : PlaneEmbeddingTree.Tree n) (a b : Leaf t) :
    ∃ k x r o,k≤(path t a).length+1 ∧ Steps search k (f 0 (path t a) (path t b) []) (f 9 x r o) ∧
      o.reverse=wire n (pairRow t a b) := by
  induction t with
  | leaf=>
    have go:=Steps.more (g:=search) (f:=f 0 (false::List.replicate n false) (false::List.replicate n false) [])
      (i:=⟨8,.pop,.pop,.keep,none⟩) rfl (same_leaf (List.replicate n false) (List.replicate n false) [])
    refine ⟨_,_,_,_,le_rfl,go,?_⟩
    simp [pairRow,zeros]
  | fork v l r ihl ihr=>
    cases a with
    | inl a=>
      cases b with
      | inl b=>
        obtain ⟨k,x,y,o,bound,walk,answer⟩:=ihl a b
        exact ⟨_,_,_,_,by simp only [path,branch,List.length_cons,List.length_append];omega,
          join (descend false (index n v) (path l a) (path l b)) walk,answer⟩
      | inr b=>
        exact ⟨_,_,_,_,by simp only [path,branch,List.length_cons,List.length_append];omega,
          split false (index n v) (path l a) (path r b),by simp [pairRow,lit]⟩
    | inr a=>
      cases b with
      | inl b=>
        exact ⟨_,_,_,_,by simp only [path,branch,List.length_cons,List.length_append];omega,
          split true (index n v) (path r a) (path l b),by simp [pairRow,lit]⟩
      | inr b=>
        obtain ⟨k,x,y,o,bound,walk,answer⟩:=ihr a b
        exact ⟨_,_,_,_,by simp only [path,branch,List.length_cons,List.length_append];omega,
          join (descend true (index n v) (path r a) (path r b)) walk,answer⟩

def machine := compile (control search) 2

theorem exact_pair (t : PlaneEmbeddingTree.Tree n) (a b : Leaf t) :
    (execute machine (path t a) (path t b)).val=wire n (pairRow t a b) := by
  obtain ⟨k,x,r,o,bound,go,out⟩:=run_path t a b
  apply (execute_stack search 2 _ _ go rfl ?_).trans out
  generalize (path t a).length=u at *
  generalize (path t b).length=v
  nlinarith only [bound,Nat.zero_le ((u+v)^2),Nat.zero_le v]

end MostLikelyDelaunay.ParityPaths

-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.EliminationRows
import MostLikelyDelaunay.Bootstrap

namespace MostLikelyDelaunay.EliminationPivot

open WordMachine Stacks StackTape TMTable TMCall
open TMRegisterScan EliminationRows PlaneEmbeddingXor

def matrix (n : ℕ) (rs : List (Row n)) : Word := bank (rs.map (wire n))

def search : Code 7 := fun (q,x,r,_) =>
  match q.val with
  | 0 => match x with
    | none => some ⟨6,.keep,.keep,.keep,some false⟩
    | some _ => some ⟨1,.pop,.keep,.keep,none⟩
  | 1 => x.map fun b=>⟨if b then 4 else 2,.pop,.keep,.keep,none⟩
  | 2 => x.map fun b=>⟨if b then 3 else 0,.pop,.keep,.keep,none⟩
  | 3 => x.map fun _=>⟨2,.pop,.keep,.keep,none⟩
  | 4 => x.map fun b=>⟨if b then 5 else 7,.pop,.keep,.keep,none⟩
  | 5 => x.map fun b=>⟨4,.pop,.keep,.keep,some b⟩
  | 6 => r.map fun _=>⟨6,.keep,.pop,.keep,some false⟩
  | _ => none

private def f (q : State 7) (x r o : Word) : Frame 7 := ⟨q,x,r,[],o⟩

private theorem copy (v tail r o : Word) :
    Steps search (record v).length (f 4 (record v++tail) r o) (f 7 tail r (v.reverse++o)) := by
  induction v generalizing o with
  | nil => exact .more rfl (.done _)
  | cons b bs ih =>
    have path:=Steps.more (g:=search) (f:=f 4 (record (b::bs)++tail) r o)
      (i:=⟨5,.pop,.keep,.keep,none⟩) rfl
      (Steps.more (i:=⟨4,.pop,.keep,.keep,some b⟩) rfl (ih (b::o)))
    simpa only [record,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using path

private theorem jump (v tail r o : Word) :
    Steps search (record v).length (f 2 (record v++tail) r o) (f 0 tail r o) := by
  induction v with
  | nil => exact .more rfl (.done _)
  | cons b bs ih=>exact .more rfl (.more rfl ih)

private theorem join {a b c t u} (one : Steps search t a b) (two : Steps search u b c) :
    Steps search (t+u) a c := by
  induction one with
  | done=>simpa only [Nat.zero_add] using two
  | more step _ ih=>rw [Nat.succ_add]; exact .more step (ih two)

private theorem fallback (n : ℕ) (o : Word) :
    Steps search n (f 6 [] (List.replicate n true) o) (f 6 [] [] (List.replicate n false++o)) := by
  induction n generalizing o with
  | zero=>exact .done _
  | succ n ih=>
    have z:=Steps.more (g:=search) (f:=f 6 [] (List.replicate (n+1) true) o)
      (i:=⟨6,.keep,.pop,.keep,some false⟩) rfl (ih (false::o))
    simpa only [List.replicate_succ' (n:=n) (a:=false),List.append_assoc,List.singleton_append] using z

private theorem zero_word (n : ℕ) : wire n (zero n)=List.replicate (n+1) false := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [wire,zero,ih,List.replicate_succ]

private theorem rows (n : ℕ) (rs : List (Row (n+1))) :
    let x:=matrix (n+1) rs
    let r:=List.replicate n true
    ∃ t z,t≤x.length+n+1 ∧ Steps search t (f 0 x r []) z ∧
      search (frameKey z)=none ∧ z.outRev.reverse=wire n (pivot n rs) := by
  induction rs with
  | nil=>
    dsimp only
    have go:=Steps.more (g:=search) (f:=f 0 [] (List.replicate n true) [])
      (i:=⟨6,.keep,.keep,.keep,some false⟩) rfl (fallback n [false])
    refine ⟨_,_,by simp [matrix,bank],go,rfl,?_⟩
    change (List.replicate n false++[false]).reverse=wire n (zero n)
    rw [zero_word,←List.replicate_succ']; simp
  | cons a as ih=>
    obtain ⟨b,v⟩:=a
    let suffix:=matrix (n+1) as
    let r:=List.replicate n true
    dsimp only
    have length_eq : (matrix (n+1) ((b,v)::as)).length=
        (record (wire n v)).length+2+suffix.length := by
      change (record (b::wire n v)++suffix).length=_
      rw [List.length_append]
      rfl
    cases b with
    | false=>
      obtain ⟨t,z,ht,rest,stop,out⟩:=ih
      have skip:=Steps.more (g:=search) (f:=f 0 (matrix (n+1) ((false,v)::as)) r [])
        (i:=⟨1,.pop,.keep,.keep,none⟩) rfl
        (Steps.more (i:=⟨2,.pop,.keep,.keep,none⟩) rfl (jump (wire n v) suffix r []))
      exact ⟨_,_,by rw [length_eq];change t≤suffix.length+n+1 at ht; omega,join skip rest,stop,out⟩
    | true=>
      have take:=Steps.more (g:=search) (f:=f 0 (matrix (n+1) ((true,v)::as)) r [])
        (i:=⟨1,.pop,.keep,.keep,none⟩) rfl
        (Steps.more (i:=⟨4,.pop,.keep,.keep,none⟩) rfl (copy (wire n v) suffix r []))
      refine ⟨_,_,by rw [length_eq];omega,take,rfl,?_⟩
      change ((wire n v).reverse++[]).reverse=wire n v
      simp

def machine := compile (control search) 2

theorem exact_pivot (n : ℕ) (rs : List (Row (n+1))) :
    (execute machine (matrix (n+1) rs) (List.replicate n true)).val=wire n (pivot n rs) := by
  obtain ⟨t,z,ht,route,halt,value⟩:=rows n rs
  apply (execute_stack search 2 _ _ route halt ?_).trans value
  simp only [List.length_replicate]
  let a:=(matrix (n+1) rs).length+n
  change t≤a+1 at ht
  change 2*t≤(a+2)^2
  nlinarith only [ht,Nat.zero_le (a^2)]

theorem native_steps (n : ℕ) (rs : List (Row (n+1))) :
    ∃ t≤2*((matrix (n+1) rs).length+n+1), ∃ final,
      Runs (control search) t (start machine (matrix (n+1) rs) (List.replicate n true)) final ∧
      control search (key final)=none ∧ final.outRev.reverse=wire n (pivot n rs) := by
  obtain ⟨t,z,ht,route,stop,out⟩:=rows n rs
  have enc : Encodes (start machine (matrix (n+1) rs) (List.replicate n true))
      (f 0 (matrix (n+1) rs) (List.replicate n true) []) :=
    ⟨rfl,load_rep _,load_rep _,load_rep _,rfl⟩
  obtain ⟨final,path,matchEnd⟩:=simulate_steps search route enc
  exact ⟨2*t,Nat.mul_le_mul_left _ ht,final,path,halt search matchEnd stop,
    (congrArg List.reverse matchEnd.2.2.2.2).trans out⟩

end MostLikelyDelaunay.EliminationPivot

-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GraphBoot

namespace MostLikelyDelaunay.SeedPrefix
open WordMachine Registers StackTape TMTable

def bank (x r a u : Word) (j : Fin 13) : Word :=
  if j=0 then x else if j=1 then r else if j=2 then a else if j=12 then u else []

def frame (q : State 3) (x r a u : Word) : Frame 3 13 := ⟨q,bank x r a u,[]⟩

private def row (q : State 3) (r a u : Op) : Instruction 3 13 :=
  ⟨q,fun j=>if j=1 then r else if j=2 then a else if j=12 then u else .keep,none⟩

def code : Code 3 13 := fun q h =>
  if q=0 then match h 1,h 12 with
    | some b,some _=>some (row 0 .pop (.push b) .pop)
    | _,_=>some (row 1 .keep .keep .keep)
  else if q=1 then
    if (h 1).isSome || (h 12).isSome then some (row 1 .pop .keep .pop)
    else some (row 2 .keep .keep .keep)
  else if q=2 then match h 2 with
    | none=>none
    | some b=>some (row 2 (.push b) .pop .keep)
  else none

private theorem changeFrame (q i : State 3) (x r a u : Word) (b c d : Op) :
    advance (frame q x r a u) (row i b c d)=frame i x (b.apply r) (c.apply a) (d.apply u) := by
  unfold advance frame
  congr 1
  funext z
  fin_cases z <;> rfl

private theorem restore (x a r : Word) :
    Steps code a.length (frame 2 x r a []) (frame 2 x (a.reverse++r) [] []) := by
  induction a generalizing r with
  | nil=>exact .done _
  | cons b bs ih=>
    apply Steps.more (i:=row 2 (.push b) .pop .keep) rfl
    rw [changeFrame]
    simpa only [Op.apply,List.tail_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using ih (b::r)

private theorem clearSeed (x a r : Word) : Steps code (r.length+1) (frame 1 x r a []) (frame 2 x [] a []) := by
  induction r with
  | nil=>apply Steps.more (i:=row 2 .keep .keep .keep) rfl;rw [changeFrame];exact .done _
  | cons b bs ih=>apply Steps.more (i:=row 1 .pop .keep .pop) rfl;rw [changeFrame];exact ih

private theorem clearRuler (x a u : Word) : Steps code (u.length+1) (frame 1 x [] a u) (frame 2 x [] a []) := by
  induction u with
  | nil=>exact clearSeed _ _ []
  | cons b bs ih=>apply Steps.more (i:=row 1 .pop .keep .pop) rfl;rw [changeFrame];exact ih

private theorem clip (x r u a : Word) :
    ∃ n,n≤r.length+u.length+2 ∧ Steps code n (frame 0 x r a u)
      (frame 2 x [] ((r.take u.length).reverse++a) []) := by
  induction r generalizing u a with
  | nil=>
    refine ⟨u.length+1+1,by simp,?_⟩
    apply Steps.more (i:=row 1 .keep .keep .keep) rfl
    rw [changeFrame]
    simpa [Op.apply] using clearRuler x a u
  | cons b bs ih=>
    cases u with
    | nil=>
      refine ⟨(b::bs).length+1+1,by simp,?_⟩
      apply Steps.more (i:=row 1 .keep .keep .keep) rfl
      rw [changeFrame]
      simpa [Op.apply] using clearSeed x a (b::bs)
    | cons v vs=>
      obtain ⟨n,le,rest⟩:=ih vs (b::a)
      refine ⟨n+1,by simp only [List.length_cons];omega,?_⟩
      apply Steps.more (i:=row 0 .pop (.push b) .pop) rfl
      rw [changeFrame]
      simpa only [Op.apply,List.tail_cons,List.length_cons,List.take_succ_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append] using rest

theorem take_seed (x r u : Word) :
    ∃ n,n≤2*(r.length+u.length+1) ∧
    Steps code n (frame 0 x r [] u) (frame 2 x (r.take u.length) [] []) ∧
    action code (frame 2 x (r.take u.length) [] [])=none := by
  obtain ⟨n,le,part⟩:=clip x r u []
  simp only [List.append_nil] at part
  have done_:=restore x (r.take u.length).reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at done_
  have final:=CoinsFuel.append_steps part done_
  refine ⟨n+(r.take u.length).length,?_,final,rfl⟩
  have h: (r.take u.length).length≤r.length:=by simp
  omega

end MostLikelyDelaunay.SeedPrefix

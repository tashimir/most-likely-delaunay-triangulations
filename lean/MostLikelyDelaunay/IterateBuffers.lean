-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.IterateControl

namespace MostLikelyDelaunay.IterateBuffers
open WordMachine Registers TMTable StackTape RegisterLink IterateControl

private theorem action_mem (p : Machine) (q : State (size p)) (v : Fin 13→Word) (b c o : Word)
    (q' : State (size p)) (ops : Fin 13→Op) (bb cc : Op) (emit : Cell) :
    advance (reg p q v b c o) ⟨q',logical ops bb cc,emit⟩ =
      reg p q' (fun j=>(ops j).apply (v j)) (bb.apply b) (cc.apply c) (emit.toList++o) := by
  unfold reg advance
  cases emit <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

private theorem reads (v : Fin 13→Word) (b c : Word) :
    (internal (fun i=>top (logical v b c i))=true) ↔ ∃ j,v j≠[] := by
  have eq:peek (fun i=>top (logical v b c i))=fun j=>top (v j) := by
    funext i;fin_cases i <;> rfl
  unfold internal
  constructor
  · intro h
    obtain ⟨j,hj⟩:=of_decide_eq_true h
    refine ⟨j,?_⟩
    rw [congrFun eq j] at hj
    intro empty;rw [empty] at hj;cases hj
  · rintro ⟨j,hj⟩
    apply decide_eq_true
    refine ⟨j,?_⟩
    rw [congrFun eq j]
    cases empty:v j with
    | nil=>exact (hj empty).elim
    | cons=>rfl

theorem wipe (p : Machine) (k : ℕ) (v : Fin 13→Word) (b c : Word)
    (h : ∀ j,(v j).length≤k) : ∃ t≤k+1,Steps (code p) t
      (reg p (gate p 2) v b c []) (reg p (gate p 3) (fun _=>[]) b c []) := by
  by_cases has:∃ j,v j≠[]
  · induction k generalizing v with
    | zero=>obtain ⟨i,ne⟩:=has;exact (ne (List.length_eq_zero_iff.mp (by have:=h i;omega))).elim
    | succ k ih=>
      let tail : Fin 13→Word:=fun j=>(v j).tail
      have next : Steps (code p) 1 (reg p (gate p 2) v b c []) (reg p (gate p 2) tail b c []) := by
        apply Steps.more (i:=⟨gate p 2,logical (fun _=>.pop) .keep .keep,none⟩)
        · change (if internal _ then _ else _)=_
          exact ite_eq_left ((reads v b c).2 has)
        · rw [action_mem];exact .done _
      have tail_h : ∀ j,(tail j).length≤k:=by
        intro j; have le:=h j; dsimp only [tail];cases e:v j <;> simp_all
      have rest : ∃ t≤k+1,Steps (code p) t (reg p (gate p 2) tail b c []) (reg p (gate p 3) (fun _=>[]) b c []) := by
        by_cases live : ∃ j,tail j≠[]
        · exact ih tail tail_h live
        · have allEmpty : tail=fun _=>[]:=by funext j;by_contra bad;exact live ⟨j,bad⟩
          refine ⟨1,by omega,?_⟩
          apply Steps.more (i:=⟨gate p 3,fun _=>.keep,none⟩)
          · change (if internal _ then _ else _)=_
            exact ite_eq_right (fun yes=>live ((reads tail b c).1 yes))
          · rw [allEmpty];exact .done _
      obtain ⟨t,ht,path⟩:=rest
      exact ⟨1+t,by omega,append _ next path⟩
  · have allEmpty : v=fun _=>[]:=by funext j;by_contra bad;exact has ⟨j,bad⟩
    refine ⟨1,by omega,?_⟩
    apply Steps.more (i:=⟨gate p 3,fun _=>.keep,none⟩)
    · change (if internal _ then _ else _)=_
      exact ite_eq_right (fun yes=>has ((reads v b c).1 yes))
    · rw [allEmpty];exact .done _

theorem reverse (p : Machine) (b x c : Word) :
    Steps (code p) (b.length+1) (reg p (gate p 3) (clean x) b c [])
      (reg p (gate p 0) (clean (b.reverse++x)) [] c []) := by
  induction b generalizing x with
  | nil=>exact .more rfl (.done _)
  | cons a b ih=>
    apply Steps.more (i:=⟨gate p 3,logical (Fin.cons (Op.push a) (fun _=>.keep)) .pop .keep,none⟩) rfl
    rw [action_mem]
    have eq:(fun i : Fin 13=>Op.apply ((Fin.cons (Op.push a) (fun _=>Op.keep) : Fin 13→Op) i) (clean x i))=clean (a::x) := by
      funext i;refine Fin.cases ?_ (fun j=>?_) i <;> rfl
    rw [eq,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (a::x)

theorem emit (p : Machine) (x o : Word) :
    Steps (code p) x.length (reg p (gate p 1) (clean x) [] [] o)
      (reg p (gate p 1) (clean []) [] [] (x.reverse++o)) := by
  induction x generalizing o with
  | nil=>exact .done _
  | cons a x ih=>
    apply Steps.more (i:=⟨gate p 1,logical (Fin.cons Op.pop (fun _=>.keep)) .keep .keep,some a⟩) rfl
    rw [action_mem]
    have eq:(fun i : Fin 13=>Op.apply ((Fin.cons Op.pop (fun _=>Op.keep) : Fin 13→Op) i) (clean (a::x) i))=clean x := by
      funext i;refine Fin.cases ?_ (fun j=>?_) i <;> rfl
    rw [eq,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (a::o)

end MostLikelyDelaunay.IterateBuffers

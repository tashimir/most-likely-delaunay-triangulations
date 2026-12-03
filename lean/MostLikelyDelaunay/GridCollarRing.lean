-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarBoundary
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace MostLikelyDelaunay.GridCollarRing
open GridTriangularCollar GridCollarMesh GridDiskFan GridDiskStars

private def seq {A B : Type} (f : A → A) (t : A → B) : ℕ → A → List B
  | 0,_ => []
  | k+1,p => t p :: seq f t k (f p)

private theorem seq_mem {A B : Type} (f : A → A) (t : A → B) (k : ℕ) (p : A) (b : B) :
    b∈seq f t k p ↔ ∃ i<k,t ((f^[i]) p)=b := by
  induction k generalizing p with
  | zero => simp [seq]
  | succ k ih =>
    rw [seq,List.mem_cons,ih]
    constructor
    · rintro (e|⟨i,lt,h⟩)
      · exact ⟨0,by omega,e.symm⟩
      · exact ⟨i+1,by omega,h⟩
    · rintro ⟨i,lt,h⟩
      cases i with
      | zero => exact .inl h.symm
      | succ i => exact .inr ⟨i,by omega,h⟩

private theorem seq_simple {A B : Type} (f : A → A) (t : A → B) (k : ℕ) (p : A)
    (separate : ∀ i<k,∀ j<k,t ((f^[i]) p)=t ((f^[j]) p) → i=j) :
    (seq f t k p).Nodup := by
  induction k generalizing p with
  | zero => simp [seq]
  | succ k ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨i,lt,eq⟩ := (seq_mem _ _ _ _ _).1 h
      have impossible := separate (i+1) (by omega) 0 (by omega) eq
      omega
    · exact ih (f p) (fun i hi j hj e => Nat.succ.inj
        (separate (i+1) (by omega) (j+1) (by omega) e))

private theorem seq_edges {A B : Type} (f : A → A) (t : A → B) (k : ℕ) (p : A) (a b : B) :
    path (t p) (seq f t k (f p)) a b ↔
      ∃ i<k,side (t ((f^[i]) p)) (t (f ((f^[i]) p))) a b := by
  induction k generalizing p with
  | zero => simp [path,seq]
  | succ k ih =>
    simp only [seq,path,ih]
    constructor
    · rintro (h|⟨i,lt,h⟩)
      · exact ⟨0,by omega,h⟩
      · exact ⟨i+1,by omega,h⟩
    · rintro ⟨i,lt,h⟩
      cases i with
      | zero => exact .inl h
      | succ i => exact .inr ⟨i,by omega,h⟩

private theorem seq_snoc {A B : Type} (f : A → A) (t : A → B) (k : ℕ) (p : A) :
    seq f t (k+1) p=seq f t k p++[t ((f^[k]) p)] := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simpa only [seq,List.cons_append,List.cons.injEq,true_and,Function.iterate_succ_apply] using ih (f p)

private theorem ofFn_seq {A B : Type} (f : A → A) (t : A → B) (k : ℕ) (p : A) :
    List.ofFn (fun i : Fin k => t ((f^[i.val]) p))=seq f t k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ,seq]
    exact congrArg (t p :: ·) (ih (f p))

variable {D V F : Type} (M : MapData D V F)

noncomputable def rotationList (p : D × Side) :=
  List.ofFn (fun i : Fin (Function.minimalPeriod (around M) p) => tip M (((around M)^[i.val]) p))

def spin : Equiv.Perm (D × Side) where
  toFun := around M
  invFun p := opposite M (next (next p))
  left_inv p := by simp only [around,face_three,twin_involutive]
  right_inv p := by simp only [around,twin_involutive,face_three]

variable [DecidableEq D] [DecidableEq V] [DecidableEq F] [Fintype D]
  (simple : ∀ d e,M.tail d=M.tail e → M.tail (M.rev d)=M.tail (M.rev e) → d=e)
  (one : ∀ p q,start M p=start M q → Orbit (around M) p q)

include simple one in

theorem cyclic_star_at (p : D × Side) : ∃ ns : List (Node V D F), ns=rotationList M p ∧ ns.Nodup ∧
    (∀ b,b∈ns ↔ graph (GridCollarCells.edges M) (start M p) b) ∧
    Interior (triangles (GridCollarCells.triangles M)) (start M p) ns := by
  classical
  let f := spin M
  let k := Function.minimalPeriod (f : _ → _) p
  have fstep (q) : f q=around M q := rfl
  have origin (i : ℕ) : start M (((f : _ → _)^[i]) p)=start M p := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',fstep,around_start,ih]
  have rel : Function.IsPeriodicPt (f : _ → _) (orderOf f) p := by
    change ((f : _ → _)^[orderOf f]) p=p
    rw [f.iterate_eq_pow,pow_orderOf_eq_one]; rfl
  have pos : 0<k := rel.minimalPeriod_pos (orderOf_pos f)
  have reach (q) (hq : start M p=start M q) : ∃ i<k,((f : _ → _)^[i]) p=q := by
    have same := (BitGridInputFirstReturn.orbit_agrees f).1 (one p q hq)
    obtain ⟨j,hj⟩ := same.exists_nat_pow_eq
    refine ⟨j%k,Nat.mod_lt _ pos,?_⟩
    change ((f : _ → _)^[j % Function.minimalPeriod (f : _ → _) p]) p=q
    rw [Function.iterate_mod_minimalPeriod_eq,f.iterate_eq_pow,hj]
  have simple_list : (seq f (tip M) k p).Nodup := by
    apply seq_simple
    intro i hi j hj eq
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj
      (simple_darts M simple _ _ ((origin i).trans (origin j).symm) eq)
  refine ⟨_,(ofFn_seq f (tip M) k p).symm,simple_list,?_,?_⟩
  · intro b
    rw [seq_mem,adjacent_iff]
    constructor
    · rintro ⟨i,_,h⟩
      exact ⟨_,origin i,h⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨i,hi,eq⟩ := reach q hq.symm
      exact ⟨i,hi,congrArg (tip M) eq⟩
  · obtain ⟨j,hj⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
    have last : ((f : _ → _)^[j]) (f p)=p := by
      change ((f : _ → _)^[j+1]) p=p
      rw [←hj];exact Function.iterate_minimalPeriod
    have close : seq f (tip M) k (f p)=seq f (tip M) j (f p)++[tip M p] := by
      rw [hj,seq_snoc,last]
    refine ⟨tip M p,seq f (tip M) j (f p),by rw [hj,seq],fun a b => ?_⟩
    rw [triangle_star,ring,←close,seq_edges]
    constructor
    · rintro ⟨q,hq,h⟩
      obtain ⟨i,hi,rfl⟩ := reach q hq.symm
      exact ⟨i,hi,h.imp id And.symm⟩
    · rintro ⟨i,_,h⟩
      exact ⟨_,origin i,h.imp id And.symm⟩

include simple one in
theorem cyclic_star (p : D × Side) : ∃ ns : List (Node V D F), ns.Nodup ∧
    (∀ b,b∈ns ↔ graph (GridCollarCells.edges M) (start M p) b) ∧
    Interior (triangles (GridCollarCells.triangles M)) (start M p) ns := by
  obtain ⟨ns,_,properties⟩ := cyclic_star_at M simple one p
  exact ⟨ns,properties⟩

end MostLikelyDelaunay.GridCollarRing

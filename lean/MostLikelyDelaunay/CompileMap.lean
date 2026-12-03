-- Supports "Completing the subdivision and stabilizing the geometry" in the paper.
import MostLikelyDelaunay.CompileLists

namespace MostLikelyDelaunay.CompileMap
open WordMachine Stacks GraphScan StackTape
open TMRegisterScan (record bank)
open CompileLists (pack)

private abbrev extent (s : ℕ) := 8*s+7
private def atPhase {s : ℕ} (q : Fin (s+1)) (i : Fin 8) : Fin (extent s+1) :=
  ⟨8*q.val+i.val, by have:=q.isLt; have:=i.isLt; dsimp [extent]; omega⟩
private def source {s} (v : Fin (extent s+1)) : Fin (s+1) :=
  ⟨v.val/8, by have:=v.isLt; dsimp [extent] at this; omega⟩
private def phase {s} (v : Fin (extent s+1)) := v.val%8

@[simp] private theorem source_at {s : ℕ} (q : Fin (s+1)) (i : Fin 8) :
    source (s:=s) (atPhase q i)=q := by apply Fin.ext; dsimp [source,atPhase]; omega
@[simp] private theorem phase_at {s : ℕ} (q : Fin (s+1)) (i : Fin 8) :
    phase (s:=s) (atPhase q i)=i.val := by dsimp [phase,atPhase]; omega

private def instr {s : ℕ} (q : Fin (s+1)) (i : Fin 8) (op : Op) (out : Cell) :
    Instruction (extent s) := ⟨atPhase q i,op,.keep,.keep,out⟩

def code {s} (p : Pass s) : Code (extent s) := fun (v,x,_,_) =>
  let q := source (s:=s) v
  match phase (s:=s) v with
  | 0 => do
    let b ← x
    if b then return instr q 1 .pop none
    else match p.finish q with
      | none => return instr 0 0 .pop (some false)
      | some f => return instr 0 (if f then 5 else 4) .pop (some true)
  | 1 => do
    let b ← x
    let (u,o) := p.move q b
    match o with
    | none => return instr u 0 .pop none
    | some f => return instr u (if f then 3 else 2) .pop (some true)
  | 2 => some (instr q 0 .keep (some false))
  | 3 => some (instr q 0 .keep (some true))
  | 4 => some (instr 0 6 .keep (some false))
  | 5 => some (instr 0 6 .keep (some true))
  | _ => some (instr 0 0 .keep (some false))

private def atFrame {s} (q : Fin (s+1)) (i : Fin 8) (x o : Word) : Frame (extent s) :=
  ⟨atPhase q i,x,[],[],o⟩

private theorem join_steps {s} {g : Code s} {n m a b c}
    (p : Steps g n a b) (r : Steps g m b c) : Steps g (m+n) a c := by
  induction p with
  | done => exact r
  | more h _ ih => exact .more h (ih r)

private theorem one_record {s} (p : Pass s) (q : Fin (s+1)) (x tail o : Word) :
    ∃ n, n ≤ 3*(record x).length ∧
    Steps (code p) n (atFrame q 0 (record x++tail) o)
      (atFrame 0 0 tail ((record (scan p q x)).reverse++o)) := by
  induction x generalizing q o with
  | nil =>
    cases h : p.finish q with
    | none =>
      refine ⟨1,by decide,?_⟩
      apply Steps.more (i:=instr 0 0 .pop (some false))
      · simp [code,atFrame,frameKey,record,top,h]
      · simpa [scan,prepend,h,record,atFrame,advance,instr,Op.apply] using
          (Steps.done (g:=code p) (atFrame 0 0 tail (false::o)))
    | some f =>
      refine ⟨3,by decide,?_⟩
      apply Steps.more (i:=instr 0 (if f then 5 else 4) .pop (some true))
      · simp [code,atFrame,frameKey,record,top,h]
      apply Steps.more (i:=instr 0 6 .keep (some f))
      · cases f <;> simp [advance,instr,code,atFrame,frameKey,top]
      apply Steps.more (i:=instr 0 0 .keep (some false))
      · simp [advance,instr,code,frameKey,top]
      simpa [advance,instr,scan,prepend,h,record,atFrame,Op.apply] using
        (Steps.done (g:=code p) (atFrame 0 0 tail (false::f::true::o)))
  | cons b bs ih =>
    obtain ⟨u,a,h⟩ : ∃ u a, p.move q b=(u,a) := ⟨_,_,rfl⟩
    cases a with
    | none =>
      obtain ⟨n,hbound,route⟩ := ih u o
      refine ⟨n+2, by simp only [record,List.length_cons] at *; omega, ?_⟩
      apply Steps.more (i:=instr q 1 .pop none)
      · simp [code,atFrame,frameKey,record,top]
      apply Steps.more (i:=instr u 0 .pop none)
      · simp [advance,instr,code,atFrame,frameKey,record,top,Op.apply,h]
      simpa [record,scan,prepend,h,atFrame,advance,instr,Op.apply] using route
    | some f =>
      obtain ⟨n,hbound,route⟩ := ih u (f::true::o)
      refine ⟨n+3, by simp only [record,List.length_cons] at *; omega, ?_⟩
      apply Steps.more (i:=instr q 1 .pop none)
      · simp [code,atFrame,frameKey,record,top]
      apply Steps.more (i:=instr u (if f then 3 else 2) .pop (some true))
      · simp [advance,instr,code,atFrame,frameKey,record,top,Op.apply,h]
      apply Steps.more (i:=instr u 0 .keep (some f))
      · cases f <;> simp [advance,instr,code,atFrame,frameKey,record,top,Op.apply]
      simpa [record,scan,prepend,h,atFrame,advance,instr,Op.apply,List.append_assoc] using route

private theorem all_records {s} (p : Pass s) (vs : List Word) (o : Word) :
    ∃ n, n ≤ 3*(bank vs).length ∧ Steps (code p) n
      (atFrame 0 0 (bank vs) o) (atFrame 0 0 [] ((bank (vs.map (scan p 0))).reverse++o)) := by
  induction vs generalizing o with
  | nil => exact ⟨0,Nat.zero_le _,.done _⟩
  | cons v vs ih =>
    obtain ⟨i,hi,r⟩ := one_record p 0 v (bank vs) o
    obtain ⟨j,hj,t⟩ := ih ((record (scan p 0 v)).reverse++o)
    refine ⟨j+i,?_,?_⟩
    · change j+i ≤ 3*(record v++bank vs).length
      rw [List.length_append]; omega
    · simpa only [bank,List.flatMap_cons,List.map_cons,List.reverse_append,List.append_assoc] using
        join_steps r t

def machine {s} (p : Pass s) := TMTable.compile (control (code p)) 3

theorem run {s} (p : Pass s) (vs : List Word) :
    (execute (machine p) (bank vs) []).val = bank (vs.map (scan p 0)) := by
  obtain ⟨n,hn,steps⟩ := all_records p vs []
  have stop : code p (frameKey (atFrame 0 0 [] ((bank (vs.map (scan p 0))).reverse++[])))=none := by
    simp [atFrame,frameKey,code,top]
  apply Eq.trans (execute_stack (code p) 3 (bank vs) [] steps stop ?_)
  · simp [atFrame]
  · simp only [List.length_nil,Nat.add_zero]
    nlinarith only [hn, Nat.zero_le ((bank vs).length^3),Nat.zero_le ((bank vs).length^2)]

theorem run_encoded {s} (p : Pass s) {α β : Type} (a : α → Word) (b : β → Word) (f : α → β)
    (h : ∀ x, scan p 0 (a x)=b (f x)) (xs : List α) :
    (execute (machine p) (pack a xs) []).val=pack b (xs.map f) := by
  have pack_eq {T : Type} (enc : T → Word) (l : List T) : pack enc l=bank (l.map enc) := by
    induction l with
    | nil => rfl
    | cons x xs ih => exact congrArg (record (enc x)++·) ih
  rw [pack_eq,run,pack_eq,List.map_map,List.map_map]
  apply congrArg bank
  exact List.map_congr_left fun x _ => h x

end MostLikelyDelaunay.CompileMap

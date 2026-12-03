-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TMRegisters

namespace MostLikelyDelaunay.TMVector
open WordMachine StackTape TMTable TMCall TMRegisterScan TMRegisters

def header (vs : List Word) (w : Word) := vs.foldr (fun v tail=>observed .inspect v tail) w

def gather (j : ℕ) : ℕ→Routine
  | 0=>skip
  | k+1=>seq (gather (j+1) k) (access j .inspect)

private theorem bank_append (a b : List Word) : bank (a++b)=bank a++bank b :=
  List.flatMap_append

theorem gather_ok (vs : List Word) (before : List Word) (w o : Word) (B K : ℕ)
    (cap : (bank (before++vs)).length≤B) (count : (before++vs).length≤K) :
    ∃ n≤vs.length*(4*B+K+9),Contract (gather before.length vs.length) n
      ⟨bank (before++vs),[],w,o⟩ ⟨bank (before++vs),[],header vs w,o⟩ := by
  induction vs generalizing before with
  | nil=>exact ⟨0,by simp,skip_ok _⟩
  | cons v vs ih=>
    have same : (before++[v])++vs=before++v::vs := by simp
    obtain ⟨n,hn,a⟩:=ih (before++[v]) (same ▸ cap) (same ▸ count)
    obtain ⟨m,hm,b⟩:=access_ok .inspect before vs v (header vs w) o
    rw [same] at a
    simp only [List.length_append,List.length_singleton] at a
    have upd : updated .inspect v=v := rfl
    rw [upd] at b
    have len : (bank before).length≤B := by
      rw [bank_append,List.length_append] at cap;omega
    rw [List.length_append] at count
    refine ⟨n+(m+1),?_,a.seq b⟩
    rw [List.length_cons,Nat.succ_mul];omega

def edit (j : ℕ) : Op→Routine
  | .keep=>skip
  | .pop=>access j .pop
  | .push b=>access j (.push b)

theorem edit_ok (op : Op) (before after : List Word) (v w o : Word) :
    ∃ n≤4*(bank before).length+before.length+8,Contract (edit before.length op) n
      ⟨bank (before++v::after),[],w,o⟩ ⟨bank (before++op.apply v::after),[],w,o⟩ := by
  cases op with
  | keep=>exact ⟨0,Nat.zero_le _,skip_ok _⟩
  | pop=>exact access_ok .pop before after v w o
  | push b=>exact access_ok (.push b) before after v w o

def executeOps (j : ℕ) : List Op→Routine
  | []=>skip
  | a::as=>seq (edit j a) (executeOps (j+1) as)

private theorem edited_length (op : Op) (v : Word) : (record (op.apply v)).length≤(record v).length+2 := by
  rw [record_length,record_length]
  cases op <;> cases v <;> simp [Op.apply] <;> omega

theorem executeOps_ok (ops : List Op) (vs before : List Word) (w o : Word) (B K : ℕ)
    (sameSize : ops.length=vs.length) (cap : (bank (before++vs)).length+2*vs.length≤B)
    (count : (before++vs).length≤K) :
    ∃ n≤vs.length*(4*B+K+9),Contract (executeOps before.length ops) n
      ⟨bank (before++vs),[],w,o⟩ ⟨bank (before++List.zipWith Op.apply ops vs),[],w,o⟩ := by
  induction ops generalizing vs before with
  | nil=>
    cases vs with
    | nil=>exact ⟨0,by simp,skip_ok _⟩
    | cons _ _=>simp at sameSize
  | cons op ops ih=>
    cases vs with
    | nil=>simp at sameSize
    | cons v vs=>
      obtain ⟨m,hm,a⟩:=edit_ok op before vs v w o
      let u:=op.apply v
      have orig : (bank (before++v::vs)).length=(bank before).length+(record v).length+(bank vs).length := by
        simp [bank,Nat.add_assoc]
      have fresh : (bank ((before++[u])++vs)).length=(bank before).length+(record u).length+(bank vs).length := by
        simp [bank,Nat.add_assoc]
      have same : (before++[u])++vs=before++u::vs := by simp
      have c : (bank ((before++[u])++vs)).length+2*vs.length≤B := by
        have h:=edited_length op v
        rw [orig,List.length_cons] at cap;rw [fresh];dsimp [u];omega
      have k : ((before++[u])++vs).length≤K := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using count
      obtain ⟨n,hn,b⟩:=ih vs (before++[u]) (Nat.succ.inj sameSize) c k
      rw [same] at b
      simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at b
      have len : (bank before).length≤B := by rw [orig] at cap;omega
      rw [List.length_append] at count
      refine ⟨m+(n+1),?_,a.seq b⟩
      rw [List.length_cons,Nat.succ_mul];omega

end MostLikelyDelaunay.TMVector

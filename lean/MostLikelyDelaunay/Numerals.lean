-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.GraphSearch
import MostLikelyDelaunay.QueryDigits

namespace MostLikelyDelaunay.Numerals
open WordMachine Stacks TMTable StackTape TMRegisterScan

def code : Code 5 := fun (q,x,r,w) =>
  match q.val with
  | 0 => x.map (fun b=>⟨if b then 1 else 2,.pop,.keep,.keep,none⟩)
  | 1 => x.map (fun b=>⟨0,.pop,.push b,.keep,none⟩)
  | 2 => if r=some false then some ⟨2,.keep,.pop,.keep,none⟩
         else some ⟨3,.keep,.keep,.keep,none⟩
  | 3 => some (match r with
         | some b=>⟨3,.keep,.pop,.push b,none⟩
         | none=>⟨4,.keep,.keep,.keep,none⟩)
  | 4 => some (match w with
         | some _=>⟨5,.keep,.keep,.keep,some true⟩
         | none=>⟨0,.keep,.keep,.keep,some false⟩)
  | _ => w.map (fun b=>⟨4,.keep,.keep,.pop,some b⟩)

private def f (q : State 5) (x r w o : Word) : Frame 5 := ⟨q,x,r,w,o⟩

private theorem join {n m x y z} (a : Steps code n x y) (b : Steps code m y z) :
    Steps code (n+m) x z := by
  induction a with
  | done=>simpa using b
  | more e _ ih=>rw [Nat.succ_add];exact .more e (ih b)

private theorem fetch (v x r o : Word) : Steps code (2*v.length+1)
    (f 0 (record v++x) r [] o) (f 2 x (v.reverse++r) [] o) := by
  induction v generalizing r with
  | nil=>exact .more rfl (.done _)
  | cons b bs ih=>
    have h:=Steps.more (g:=code) (f:=f 0 (record (b::bs)++x) r [] o)
      (i:=⟨1,.pop,.keep,.keep,none⟩) rfl (Steps.more
        (i:=⟨0,.pop,.push b,.keep,none⟩) rfl (ih (b::r)))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,Nat.add_assoc] using h

def strip : Word→Word
  | false::bs=>strip bs
  | xs=>xs

private theorem skipped (r x o : Word) : ∃ n≤r.length+1,Steps code n
    (f 2 x r [] o) (f 3 x (strip r) [] o) := by
  induction r with
  | nil=>exact ⟨1,by simp,.more rfl (.done _)⟩
  | cons b bs ih=>
    cases b with
    | true=>exact ⟨1,by simp,.more rfl (.done _)⟩
    | false=>
      obtain ⟨n,hn,path⟩:=ih
      exact ⟨n+1,by simp only [List.length_cons];omega,.more rfl path⟩

private theorem turn (r w x o : Word) : Steps code (r.length+1)
    (f 3 x r w o) (f 4 x [] (r.reverse++w) o) := by
  induction r generalizing w with
  | nil=>exact .more rfl (.done _)
  | cons b bs ih=>
    have h:=Steps.more (g:=code) (f:=f 3 x (b::bs) w o)
      (i:=⟨3,.keep,.pop,.push b,none⟩) rfl (ih (b::w))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_assoc] using h

private theorem write (v x o : Word) : Steps code (2*v.length+1)
    (f 4 x [] v o) (f 0 x [] [] ((record v).reverse++o)) := by
  induction v generalizing o with
  | nil=>exact .more rfl (.done _)
  | cons b bs ih=>
    have h:=Steps.more (g:=code) (f:=f 4 x [] (b::bs) o)
      (i:=⟨5,.keep,.keep,.keep,some true⟩) rfl (Steps.more
        (i:=⟨4,.keep,.keep,.pop,some b⟩) rfl (ih (b::true::o)))
    simpa only [record,List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,
      List.length_cons,Nat.mul_succ,Nat.add_assoc] using h

private theorem strip_append (x : Word) (b : Bool) :
    strip (x++[b])=if strip x=[] then strip [b] else strip x++[b] := by
  induction x with
  | nil=>rfl
  | cons c x ih=>cases c with
    | false=>exact ih
    | true=>rfl

private theorem exact_bits (bs : Word) :
    (strip bs.reverse).reverse=(bs.foldr Nat.bit 0).bits := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    rw [List.reverse_cons,strip_append,List.foldr_cons]
    by_cases h : bs.foldr Nat.bit 0=0
    · rw [h] at ih ⊢
      have e : strip bs.reverse=[] := List.reverse_eq_nil_iff.mp ih
      cases b <;> simp [e,strip]
    · have e : strip bs.reverse≠[] := by
        intro eq
        rw [eq] at ih
        apply h
        have := congrArg (List.foldr Nat.bit 0) ih
        have value (n:ℕ) : n.bits.foldr Nat.bit 0=n := by
          induction n using Nat.binaryRec' with
          | zero=>rfl
          | bit a n pos rec=>simp [Nat.bits_append_bit n a pos,rec]
        simpa [value] using this.symm
      rw [ite_eq_right e,List.reverse_append,Nat.bits_append_bit _ _ (fun hn=>False.elim (h hn))]
      simp [ih]

private theorem smaller (v : Word) : (strip v).length≤v.length := by
  induction v with
  | nil=>decide
  | cons b bs ih=>cases b with
    | false=>exact ih.trans (by simp)
    | true=>exact le_rfl

theorem one_field (v x o : Word) : ∃ n≤6*v.length+4,Steps code n
    (f 0 (record v++x) [] [] o) (f 0 x [] [] ((record (v.foldr Nat.bit 0).bits).reverse++o)) := by
  obtain ⟨n,hn,path⟩:=skipped v.reverse x o
  have start:=fetch v x [] o
  rw [List.append_nil] at start
  have mid:=turn (strip v.reverse) [] x o
  rw [List.append_nil] at mid
  have z:=join (join (join start path) mid) (write (strip v.reverse).reverse x o)
  have bound:=smaller v.reverse
  simp only [List.length_reverse] at hn bound z
  rw [exact_bits] at z
  exact ⟨_,by omega,z⟩

private theorem length_record (v : Word) : (record v).length=2*v.length+1 := by
  induction v with
  | nil=>rfl
  | cons b bs ih=>simp [record,ih];omega

theorem fields (vs : List Word) (o : Word) : ∃ n≤4*(bank vs).length, Steps code n
    (f 0 (bank vs) [] [] o) (f 0 [] [] [] ((Words.encode (vs.map (List.foldr Nat.bit 0))).reverse++o)) := by
  induction vs generalizing o with
  | nil=>exact ⟨0,by decide,.done _⟩
  | cons v vs ih=>
    obtain ⟨a,ha,one⟩:=one_field v (bank vs) o
    obtain ⟨b,hb,rest⟩:=ih ((record (v.foldr Nat.bit 0).bits).reverse++o)
    have eq : Words.encode ((v.foldr Nat.bit 0)::(vs.map (List.foldr Nat.bit 0)))=
        record (v.foldr Nat.bit 0).bits++Words.encode (vs.map (List.foldr Nat.bit 0)) := by
      simp only [←GraphSearch.bank_bits,List.map_cons,bank,List.flatMap_cons]
    refine ⟨a+b,?_,?_⟩
    · change a+b≤4*(record v++bank vs).length
      rw [List.length_append,length_record];omega
    · rw [List.map_cons,eq,List.reverse_append,List.append_assoc]
      exact join one rest

def machine := compile (control code) 4

theorem canonical_fields (vs : List Word) : (execute machine (bank vs) []).val=
    Words.encode (vs.map (List.foldr Nat.bit 0)) := by
  obtain ⟨n,hn,path⟩:=fields vs []
  rw [List.append_nil] at path
  apply (execute_stack code 4 _ [] path rfl ?_).trans
  · simp [f]
  · generalize (bank vs).length=a at *
    simp only [List.length_nil,Nat.add_zero]
    nlinarith only [hn,Nat.zero_le (a^4),Nat.zero_le (a^3),Nat.zero_le (a^2),Nat.zero_le a]

end MostLikelyDelaunay.Numerals

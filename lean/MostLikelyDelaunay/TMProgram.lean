-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.TMStep

namespace MostLikelyDelaunay.TMProgram
open WordMachine TMTable TMCall TMBranch TMSelect
open TMRegisterScan TMRegisters TMVector StackTape Registers TMStep

private theorem record_edit (a : Op) (v : Word) : (record (a.apply v)).length≤(record v).length+2 := by
  rw [record_length,record_length]
  cases a <;> cases v <;> simp [Op.apply] <;> omega

private theorem zip_bits (ops : List Op) (vs : List Word) :
    (bank (List.zipWith Op.apply ops vs)).length≤(bank vs).length+2*vs.length := by
  induction ops generalizing vs with
  | nil=>simp [bank]
  | cons a as ih=>
    cases vs with
    | nil=>simp [bank]
    | cons v vs=>
      have h:=ih vs
      have m:=record_edit a v
      change (record (a.apply v)++bank (List.zipWith Op.apply as vs)).length≤(record v++bank vs).length+2*(vs.length+1)
      rw [List.length_append,List.length_append];omega

theorem growth {s k} (f : Frame s k) (i : Instruction s k) : regBits (advance f i)≤regBits f+2*k := by
  have eq : List.zipWith Op.apply (List.ofFn i.ops) (regs f)=regs (advance f i) := by
    apply List.ext_getElem <;> simp [regs,advance]
  have h:=zip_bits (List.ofFn i.ops) (regs f)
  rw [eq,show (regs f).length=k from List.length_ofFn] at h
  exact h

def live (h : Heads) := h.2.2.isSome
def program {s k} (g : Code s k) := loop live (body g)

private theorem live_state {s k} (f : Frame s k) : live (readData (packed f))=true := by
  change ((stateWord f.state.val).head?).isSome=true
  cases eq:f.state.val with
  | zero=>rfl
  | succ n=>rfl

private theorem iterates {s k} (g : Code s k) {t : ℕ} {f z : Frame s k} (h : Steps g t f z)
    (stop : action g z=none) (B : ℕ) (room : regBits f+2*k*(t+1)≤B) :
    ∃ n≤(t+1)*(work s k B+2),Iterates live (body g) n (packed f) (stopped z) := by
  induction h generalizing B with
  | done x=>
    obtain ⟨m,hm,p⟩:=body_ok g x B (by simpa only [Nat.zero_add,Nat.mul_one] using room)
    rw [stop] at p
    exact ⟨m+(0+2),by omega,.more (live_state x) p (.done _ rfl)⟩
  | more act rest ih=>
    rename_i n f i z
    have fnext : regBits (advance f i)+2*k*(n+1)≤B := by
      have incr:=growth f i
      rw [Nat.mul_succ (2*k) (n+1)] at room
      omega
    obtain ⟨m,hm,p⟩:=body_ok g f B (by
      have stepLe : 2*k≤2*k*(n+1+1) := Nat.le_mul_of_pos_right _ (by omega)
      omega)
    rw [act] at p
    obtain ⟨l,hl,tail⟩:=ih stop B fnext
    refine ⟨m+(l+2),?_,.more (live_state f) p tail⟩
    rw [Nat.succ_mul (n+1)]
    omega

theorem program_ok {s k} (g : Code s k) {N : ℕ} {f z : Frame s k}
    (run : Steps g N f z) (stop : action g z=none) :
    ∃ n≤(N+1)*(work s k (regBits f+2*k*(N+1))+2),
      Contract (program g) n (packed f) (stopped z) := by
  obtain ⟨n,h,ok⟩:=iterates g run stop _ (Nat.le_refl _)
  exact ⟨n,h,loop_ok _ _ ok⟩

theorem quadratic (s k N r : ℕ) :
    (N+1)*(work s k (r+2*k*(N+1))+2)≤(work s k (1+2*k)+2)*(r+N+1)^2 := by
  let t:=r+N+1
  have h : 1≤t := by dsimp [t];omega
  have rt : r≤t := by dsimp [t];omega
  have nt : N+1≤t := by dsimp [t];omega
  have up : r+2*k*(N+1)≤(1+2*k)*t := by
    simpa only [Nat.add_mul,Nat.one_mul] using Nat.add_le_add rt (Nat.mul_le_mul_left (2*k) nt)
  have add (a : ℕ) : a≤a*t := Nat.le_mul_of_pos_right _ h
  have inside : 4*(r+2*k*(N+1))+k+9≤(4*(1+2*k)+k+9)*t := by
    calc
      _ ≤ 4*((1+2*k)*t)+k*t+9*t :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ up) (add k)) (add 9)
      _ = _ := by ring
  have w : work s k (r+2*k*(N+1))+2≤(work s k (1+2*k)+2)*t := by
    unfold work
    calc
      _ ≤ 2*(k*((4*(1+2*k)+k+9)*t))+(8*k)*t+(7*(s+1))*t+10*t+2*t :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ inside)) (add (8*k))) (add (7*(s+1)))) (add 10)) (add 2)
      _ = _ := by ring
  calc
    _ ≤ t*((work s k (1+2*k)+2)*t) := Nat.mul_le_mul nt w
    _ = _ := by change _=(work s k (1+2*k)+2)*t^2;ring

end MostLikelyDelaunay.TMProgram

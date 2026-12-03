-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.GraphCompare
import MostLikelyDelaunay.GraphSearch
import MostLikelyDelaunay.Bootstrap
import MostLikelyDelaunay.TMProgram
import MostLikelyDelaunay.DecoderBits

namespace MostLikelyDelaunay.GraphFaces
open WordMachine StackTape Registers TMCall TMProgram TMStep

abbrev Triple (α : Type) := Fin 3→α
abbrev Matrix (α : Type) := Fin 3→Fin 3→α

def slots {α} (m : Matrix α) (a b : Triple α) : Fin 15→α :=
  ![m 0 0,m 0 1,m 0 2,m 1 0,m 1 1,m 1 2,m 2 0,m 2 1,m 2 2,a 0,a 1,a 2,b 0,b 1,b 2]
private def mi : Matrix (Fin 15) := ![![0,1,2],![3,4,5],![6,7,8]]
private def ai : Triple (Fin 15) := ![9,10,11]
private def bi : Triple (Fin 15) := ![12,13,14]

private theorem access_m {α} (m : Matrix α) (a b : Triple α) (i j : Fin 3) :
    slots m a b (mi i j)=m i j := by fin_cases i <;> fin_cases j <;> rfl
private theorem access_a {α} (m : Matrix α) (a b : Triple α) (i : Fin 3) :
    slots m a b (ai i)=a i := by fin_cases i <;> rfl
private theorem access_b {α} (m : Matrix α) (a b : Triple α) (i : Fin 3) :
    slots m a b (bi i)=b i := by fin_cases i <;> rfl

private def eitherSide (h : Matrix Bool) := decide ((∀ i,∃ j,h i j=true) ∧ ∀ j,∃ i,h i j=true)
private def marker (b : Bool) : Word := if b then [true] else []
private def update (used diff : Bool) : Op := if !used && diff then .push true else .keep
private theorem mark_ok (u d : Bool) : (update u d).apply (marker u)=marker (u||d) := by
  cases u <;> cases d <;> rfl
private theorem marked (u : Bool) : (top (marker u)).isSome=u := by cases u <;> rfl

private def row (m d : Matrix Bool) : Instruction 1 15 :=
  ⟨0,slots (fun i j=>update (m i j) (d i j)) (fun _=>.pop) (fun _=>.pop),none⟩
private def endRow (v : Bool) : Instruction 1 15 := ⟨1,fun _=>.keep,some v⟩

def code : Code 1 15 := fun q h=>
  if q.val=1 then none else
  let m : Matrix Bool:=fun i j=>(h (mi i j)).isSome
  let has:=decide (∃ i,(h (ai i)).isSome=true ∨ (h (bi i)).isSome=true)
  let d : Matrix Bool:=fun i j=>(h (ai i)).getD false != (h (bi j)).getD false
  some (if has then row m d else endRow (eitherSide (fun i j=>!(m i j))))

private def frame (m : Matrix Bool) (a b : Triple Word) (q : Fin 2 := 0) (o : Word := []) : Frame 1 15 :=
  ⟨q,slots (fun i j=>marker (m i j)) a b,o⟩

private def more (a b : Triple Word) := decide (∃ i,(top (a i)).isSome=true ∨ (top (b i)).isSome=true)
private def diff (a b : Triple Word) : Matrix Bool := fun i j=>(top (a i)).getD false != (top (b j)).getD false

private theorem on_frame (m : Matrix Bool) (a b : Triple Word) :
    action code (frame m a b)=some (if more a b then row m (diff a b) else endRow (eitherSide fun i j=>!(m i j))) := by
  simp [action,frame,code,more,access_a,access_b,access_m,marked]
  rfl

private theorem advance_row (m d : Matrix Bool) (a b : Triple Word) :
    advance (frame m a b) (row m d)=frame (fun i j=>m i j||d i j) (fun i=>(a i).tail) (fun j=>(b j).tail) := by
  unfold advance row frame
  congr 1
  funext j
  fin_cases j <;> first | exact mark_ok .. | rfl

private def matched (m : Matrix Bool) (a b : Triple Word) : Matrix Bool :=
  fun i j=>!(m i j) && decide (GraphCompare.value (a i)=GraphCompare.value (b j))

private theorem digits (x y : Word) :
    GraphCompare.value x=GraphCompare.value y ↔
      (top x).getD false=(top y).getD false ∧ GraphCompare.value x.tail=GraphCompare.value y.tail := by
  cases x with
  | nil=>cases y with
         | nil=>simp
         | cons b v=>cases b <;> simp [top,GraphCompare.value,Nat.bit];omega
  | cons a u=>cases y with
              | nil=>cases a <;> simp [top,GraphCompare.value,Nat.bit]
              | cons b v=>cases a <;> cases b <;> simp [top,GraphCompare.value,Nat.bit] <;> omega

private theorem survives (m : Matrix Bool) (a b : Triple Word) :
    matched (fun i j=>m i j||diff a b i j) (fun i=>(a i).tail) (fun j=>(b j).tail)=matched m a b := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [matched,diff,digits (a i) (b j),and_assoc]

private theorem trace (t : ℕ) (m : Matrix Bool) (a b : Triple Word)
    (fits : ∀ i,(a i).length≤t ∧ (b i).length≤t) :
    ∃ n z,n≤t+1 ∧ Steps code n (frame m a b) z ∧ action code z=none ∧ z.outRev=[eitherSide (matched m a b)] := by
  by_cases work:more a b=true
  · cases t with
    | zero=>
      obtain ⟨i,live⟩:=of_decide_eq_true (show decide _=true from work)
      have ai:(a i)=[]:=List.length_eq_zero_iff.mp (by have:=(fits i).1;omega)
      have bi:(b i)=[]:=List.length_eq_zero_iff.mp (by have:=(fits i).2;omega)
      simp [ai,bi,top] at live
    | succ t=>
      obtain ⟨n,z,hn,p,halt,out⟩:=trace t (fun i j=>m i j||diff a b i j) (fun i=>(a i).tail) (fun j=>(b j).tail)
        (fun i=>by have:=fits i;simp only [List.length_tail];omega)
      have act:=on_frame m a b
      rw [work,ite_eq_left rfl] at act
      rw [survives] at out
      refine ⟨n+1,z,by omega,.more act ?_,halt,out⟩
      rw [advance_row];exact p
  · have empty (i : Fin 3) : a i=[] ∧ b i=[] := by
      have absent:¬(∃ i,(top (a i)).isSome=true ∨ (top (b i)).isSome=true) := fun h=>work (decide_eq_true h)
      have nope:=not_or.mp (show ¬((top (a i)).isSome=true ∨ (top (b i)).isSome=true) from fun h=>absent ⟨i,h⟩)
      cases ax:a i <;> cases by':b i <;> simp_all [top]
    have eq : matched m a b=(fun i j=>!(m i j)) := by
      funext i j
      simp [matched,(empty i).1,(empty j).2]
    have act:=on_frame m a b
    rw [ite_eq_right work] at act
    let i:=endRow (eitherSide (fun i j=>!(m i j)))
    refine ⟨1,advance (frame m a b) i,by omega,.more act (.done _),rfl,?_⟩
    rw [eq];rfl
termination_by t

def fields (f : DecoderBits.Face) : Triple Word := ![f.1.bits,f.2.1.bits,f.2.2.bits]
private def vertices (f : DecoderBits.Face) : Triple ℕ := ![f.1,f.2.1,f.2.2]
def initial (a b : DecoderBits.Face) := frame (fun _ _=>false) (fields a) (fields b)

private theorem value_nat (n : ℕ) : GraphCompare.value n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero=>rfl
  | bit b n nz ih=>simp [Nat.bits_append_bit n b nz,GraphCompare.value] at *;rw [ih]

private theorem in_vertices (a : DecoderBits.Face) (v : ℕ) :
    v∈DecoderBits.set a ↔ ∃ i,vertices a i=v := by
  simp only [DecoderBits.set,List.mem_toFinset,DecoderBits.labels,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨i,rfl⟩;fin_cases i <;> simp [vertices]

private theorem matches_faces (a b : DecoderBits.Face) :
    eitherSide (matched (fun _ _=>false) (fields a) (fields b))=decide (DecoderBits.set a=DecoderBits.set b) := by
  have val (a : DecoderBits.Face) (i : Fin 3) :
      GraphCompare.value (fields a i)=vertices a i := by fin_cases i <;> exact value_nat _
  apply Bool.eq_iff_iff.mpr
  simp only [eitherSide,matched,Bool.not_false,Bool.true_and,decide_eq_true_eq,val]
  constructor
  · rintro ⟨u,v⟩
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨i,rfl⟩:=(in_vertices a _).mp hx
      obtain ⟨j,h⟩:=u i
      exact (in_vertices b _).mpr ⟨j,h.symm⟩
    · intro x hx
      obtain ⟨j,rfl⟩:=(in_vertices b _).mp hx
      exact (in_vertices a _).mpr (v j)
  · intro eq
    constructor
    · intro i
      obtain ⟨j,h⟩:=(in_vertices b _).mp (eq ▸ (in_vertices a _).mpr ⟨i,rfl⟩)
      exact ⟨j,h.symm⟩
    · intro j
      exact (in_vertices a _).mp (eq.symm ▸ (in_vertices b _).mpr ⟨j,rfl⟩)

theorem register_check (a b : DecoderBits.Face) (w : ℕ) (ha : DecoderBits.fits w a)
    (hb : DecoderBits.fits w b) :
    ∃ n z,n≤w+1 ∧ Steps code n (initial a b) z ∧ action code z=none ∧ z.outRev=[(DecoderBits.equalFace w a b).val] := by
  have bound (a : DecoderBits.Face) (fit : DecoderBits.fits w a) (i : Fin 3) :
      (fields a i).length≤w := by
    have h:=fit (vertices a i) ((List.mem_toFinset.mp ((in_vertices a _).mpr ⟨i,rfl⟩)))
    fin_cases i <;> exact h
  obtain ⟨n,z,le,path,stop,out⟩:=trace w (fun _ _=>false) (fields a) (fields b) (fun i=>⟨bound a ha i,bound b hb i⟩)
  rw [matches_faces,←(DecoderBits.equal_spec w a b ha hb).1] at out
  exact ⟨n,z,le,path,stop,out⟩

private def padding : Stacks.Code 10 := fun (q,_,_,_)=>
  if h:q.val<9 then some ⟨⟨q.val+1,by omega⟩,.push false,.keep,.keep,none⟩
  else if q.val=9 then some ⟨10,.keep,.keep,.push false,none⟩ else none

private theorem pad_ok (x : Word) : Contract (fromStacks padding) 20 ⟨x,[],[],[]⟩
    ⟨List.replicate 9 false++x,[],[false],[]⟩ := by
  apply of_steps (i:=10) (n:=10) padding
  · exact .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.done _))))))))))
  · rfl

def wire (a b : DecoderBits.Face) := Words.encode (DecoderBits.labels a++DecoderBits.labels b)

private theorem initial_layout (a b : DecoderBits.Face) :
    packed (initial a b)=⟨List.replicate 9 false++wire a b,[],[false],[]⟩ := by
  have bytes : TMRegisterScan.bank (regs (initial a b))=List.replicate 9 false++wire a b := by
    let v:=DecoderBits.labels a++DecoderBits.labels b
    change TMRegisterScan.bank (List.replicate 9 ([]:Word)++v.map Nat.bits)=_
    rw [show TMRegisterScan.bank (List.replicate 9 ([]:Word)++v.map Nat.bits)=
        TMRegisterScan.bank (List.replicate 9 ([]:Word))++TMRegisterScan.bank (v.map Nat.bits)
        from List.flatMap_append,Bootstrap.empty_bank,GraphSearch.bank_bits]
    rfl
  exact congrArg (fun bs=>Data.mk bs [] [false] []) bytes

private theorem width_le {v : Word} {vs : List Word} (h:v∈vs) : v.length≤(TMRegisterScan.bank vs).length := by
  induction vs with
  | nil=>simp at h
  | cons a as' ih=>
    have e : (TMRegisterScan.bank (a::as')).length=2*a.length+1+(TMRegisterScan.bank as').length := by
      change (TMRegisterScan.record a++TMRegisterScan.bank as').length=_
      rw [List.length_append,Bootstrap.record_size]
    rw [e]
    rcases List.mem_cons.mp h with rfl|hs
    · omega
    · have:=ih hs;omega

private theorem wire_fits (a b : DecoderBits.Face) :
    DecoderBits.fits (wire a b).length a ∧ DecoderBits.fits (wire a b).length b := by
  have ok (v : ℕ) (h:v∈DecoderBits.labels a++DecoderBits.labels b) : v.bits.length≤(wire a b).length := by
    have mem : v.bits∈(DecoderBits.labels a++DecoderBits.labels b).map Nat.bits := List.mem_map.mpr ⟨v,h,rfl⟩
    have :=width_le mem
    rw [GraphSearch.bank_bits] at this
    exact this
  exact ⟨fun x h=>ok x (List.mem_append_left _ h),fun x h=>ok x (List.mem_append_right _ h)⟩

def routine := seq (fromStacks padding) (program code)
def coefficient := 121*(work 1 15 (1+2*15)+2)+21

theorem machine_check (a b : DecoderBits.Face) :
    (execute (TMTable.compile routine.control (coefficient+2)) (wire a b) []).val=
      [decide (DecoderBits.set a=DecoderBits.set b)] := by
  let m:=(wire a b).length
  obtain ⟨ha,hb⟩:=wire_fits a b
  obtain ⟨N,z,len,path,halt,out⟩:=register_check a b m ha hb
  obtain ⟨t,ht,p⟩:=program_ok code path halt
  have size : regBits (initial a b)=9+m := by
    have e:=congrArg (fun d=>d.x.length) (initial_layout a b)
    change _= (List.replicate 9 false++wire a b).length at e
    change (packed (initial a b)).x.length=9+(wire a b).length
    simpa only [List.length_append,List.length_replicate] using e
  have per:=ht.trans (quadratic 1 15 N (regBits (initial a b)))
  rw [size] at per
  have room:9+m+N+1≤11*(m+1):=by omega
  have thick:=Nat.mul_le_mul_left (work 1 15 (1+2*15)+2) (Nat.pow_le_pow_left room 2)
  have limit : t≤(121*(work 1 15 (1+2*15)+2))*(m+1)^2 := by
    calc
      _ ≤ _ := per.trans thick
      _ = _ := by ring
  rw [initial_layout] at p
  have done_ := (pad_ok (wire a b)).seq p
  have enough : 20+(t+1)≤coefficient*((wire a b).length+([]:Word).length+1)^2 := by
    change 20+(t+1)≤(121*(work 1 15 (1+2*15)+2)+21)*(m+1)^2
    nlinarith only [limit,Nat.zero_le m,Nat.zero_le (m^2)]
  have ans:=output coefficient 2 done_ enough
  change _=z.outRev.reverse at ans
  rw [out,(DecoderBits.equal_spec m a b ha hb).1] at ans
  exact ans

end MostLikelyDelaunay.GraphFaces

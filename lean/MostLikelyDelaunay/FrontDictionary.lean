-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.FrontRank
import MostLikelyDelaunay.SyntaxFilter
import MostLikelyDelaunay.Driver
import MostLikelyDelaunay.RegisterLink

namespace MostLikelyDelaunay.FrontDictionary
open WordMachine Registers TMTable StackTape
open TMRegisterScan (record bank)

private def f (q : State 14) (x r w a o : Word) : Frame 14 4 := ⟨q,![r,x,w,a],o⟩
private def ins (q : State 14) (x r w a : Op) (emit : Cell := none) : Instruction 14 4 :=
  ⟨q,![r,x,w,a],emit⟩
private def put (bit : Cell) (o : Word) : Word := match bit with | some b=>b::o | none=>o
private theorem advances (q p : State 14) (x r w a o : Word) (i j k l : Op) (b : Cell) :
    advance (f q x r w a o) (ins p i j k l b) =
      f p (i.apply x) (j.apply r) (k.apply w) (l.apply a) (put b o) := by
  have hw : (fun z=>((ins p i j k l b).ops z).apply ((f q x r w a o).words z)) =
      ![j.apply r,i.apply x,k.apply w,l.apply a] := by funext z;fin_cases z <;> rfl
  unfold advance
  rw [hw]
  cases b <;> rfl

private def tag (ok : Bool) : State 14 := if ok then 5 else 6
private def dat (ok : Bool) : State 14 := if ok then 7 else 8
private def und (ok : Bool) : State 14 := if ok then 9 else 10
private def quiet (q : State 14) := ins q .keep .keep .keep .keep
private def take (q : State 14) (b : Bool) := ins q .keep .pop .keep (.push b)
private def readTag (ok : Bool) (x r : Cell) : Option (Instruction 14 4) := do
  let b ← r
  return take (if b then dat ok else und (ok && x.isNone)) b
private def readData (ok : Bool) (x r : Cell) : Option (Instruction 14 4) := do
  let b ← r
  return match x with
  | none=>take (tag false) b
  | some c=>ins (tag (ok && (c==b))) .pop .pop (.push c) (.push b)
private def unwind (ok : Bool) (w : Cell) : Instruction 14 4 := match w with
  | none=>quiet (if ok then 13 else 4)
  | some b=>ins (und ok) (.push b) .keep .pop .keep

def code : Code 14 4 := fun q h=>
  let r:=h 0; let x:=h 1; let w:=h 2; let a:=h 3
  match q.val with
  | 0=>r.map (fun _=>quiet 1)
  | 1=>r.map (fun b=>ins (if b then 2 else 3) .keep .pop .keep .keep)
  | 2=>r.map (fun b=>ins 1 .keep .pop (.push b) .keep)
  | 3=>some (match w with | none=>quiet 4 | some b=>ins 3 (.push b) .keep .pop .keep)
  | 4=>some (quiet (if r.isNone then 11 else tag true))
  | 5=>readTag true x r
  | 6=>readTag false x r
  | 7=>readData true x r
  | 8=>readData false x r
  | 9=>some (unwind true w)
  | 10=>some (unwind false w)
  | 11=>some (match x with | none=>ins 14 .keep .keep .keep .keep (some false)
                           | some _=>ins 12 .keep .keep .keep .keep (some true))
  | 12=>x.map (fun b=>ins 11 .pop .keep .keep .keep (some b))
  | 13=>some (match x with | none=>quiet 14 | some _=>ins 13 .pop .keep .keep .keep)
  | _=>some (match a with | none=>quiet 0 | some b=>ins 14 .keep (.push b) .keep .pop)

private theorem hop {g : Code 14 4} {q p : State 14} {x r w a o : Word} {j k l h : Op} {b : Cell} {n : ℕ}
    {z : Frame 14 4} (go : action g (f q x r w a o)=some (ins p j k l h b))
    (rest : Steps g n (f p (j.apply x) (k.apply r) (l.apply w) (h.apply a) (put b o)) z) :
    Steps g (n+1) (f q x r w a o) z :=
  .more go (by rw [advances];exact rest)

private def last (ok : Bool) (x r a o : Word) := f (if ok then 13 else 4) x r [] a o

def probeCode : Code 14 4 := fun q h=>if 5≤q.val ∧ q.val≤10 then code q h else none

theorem lift_steps {s k} {a b : Code s k} (incl : ∀ q hs i,a q hs=some i→b q hs=some i)
    {n u z} (p : Steps a n u z) : Steps b n u z := by
  induction p with
  | done=>exact .done _
  | more h _ ih=>exact .more (incl _ _ _ h) ih

private theorem undoPath (ok : Bool) (w x r a o : Word) :
    Steps probeCode (w.length+1) (f (und ok) x r w a o) (last ok (w.reverse++x) r a o) := by
  induction w generalizing x with
  | nil=>cases ok <;> exact hop (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=none) rfl (.done _)
  | cons d ds ih=>
    have go : action probeCode (f (und ok) x r (d::ds) a o)=some (ins (und ok) (.push d) .keep .pop .keep) := by cases ok <;> rfl
    have p := hop go (ih (d::x))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using p

private theorem probeTrial (v x w r a o : Word) (ok : Bool) :
    ∃ n,n≤3*v.length+w.length+2 ∧ Steps probeCode n (f (tag ok) x (record v++r) w a o)
      (last (ok && (x==v)) (w.reverse++x) r ((record v).reverse++a) o) := by
  induction v generalizing x w ok a with
  | nil=>
    refine ⟨w.length+2,by simp,?_⟩
    have go : action probeCode (f (tag ok) x (record []++r) w a o)=some (take (und (ok && (x==[]))) false) := by
      cases x <;> cases ok <;> rfl
    exact hop go (undoPath _ w x r (false::a) o)
  | cons d ds ih=>
    have first : action probeCode (f (tag ok) x (record (d::ds)++r) w a o)=some (take (dat ok) true) := by cases ok <;> rfl
    cases x with
    | nil=>
      obtain ⟨n,le,p⟩:=ih [] w (d::true::a) false
      refine ⟨n+2,by simp only [List.length_cons];omega,hop first ?_⟩
      have go : action probeCode (f (dat ok) [] (d::(record ds++r)) w (true::a) o)=some (take (tag false) d) := by cases ok <;> rfl
      apply hop go
      cases ok <;> simpa [record,Op.apply,put,List.append_assoc] using p
    | cons c cs=>
      obtain ⟨n,le,p⟩:=ih cs (c::w) (d::true::a) (ok && (c==d))
      refine ⟨n+2,by simp only [List.length_cons] at le ⊢;omega,hop first ?_⟩
      have go : action probeCode (f (dat ok) (c::cs) (d::(record ds++r)) w (true::a) o)=some (ins (tag (ok && (c==d))) .pop .pop (.push c) (.push d)) := by cases ok <;> rfl
      apply hop go
      simpa [record,Op.apply,put,Bool.and_assoc,List.append_assoc] using p

def probeFrame := f
theorem probe (v x r a o : Word) :
    ∃ n,n≤3*v.length+2 ∧ Steps probeCode n (probeFrame 5 x (record v++r) [] a o)
      (probeFrame (if x=v then 13 else 4) x r [] ((record v).reverse++a) o) := by
  simpa [probeFrame,tag,last] using probeTrial v x [] r a o true

private theorem trial (v x w r a o : Word) (ok : Bool) :
    ∃ n,n≤3*v.length+w.length+2 ∧ Steps code n (f (tag ok) x (record v++r) w a o)
      (last (ok && (x==v)) (w.reverse++x) r ((record v).reverse++a) o) := by
  obtain ⟨n,d,h⟩:=probeTrial v x w r a o ok
  refine ⟨n,d,lift_steps (fun q hs i hi=>?_) h⟩
  dsimp only [probeCode] at hi
  split at hi
  · exact hi
  · contradiction

private theorem readKey (v w r a o : Word) :
    Steps code (2*v.length+1) (f 1 [] (record v++r) w a o) (f 3 [] r (v.reverse++w) a o) := by
  induction v generalizing w with
  | nil=>exact hop (j:=.keep) (k:=.pop) (l:=.keep) (h:=.keep) (b:=none) rfl (.done _)
  | cons b vs ih=>
    have p:=hop (q:=1) (p:=2) (x:=[]) (r:=record (b::vs)++r) (w:=w) (a:=a) (o:=o)
      (j:=.keep) (k:=.pop) (l:=.keep) (h:=.keep) (b:=none) rfl
      (hop (p:=1) (j:=.keep) (k:=.pop) (l:=.push b) (h:=.keep) (b:=none) rfl (ih (b::w)))
    convert p using 1; simp [List.append_assoc]

private theorem reverseKey (w x r a o : Word) :
    Steps code (w.length+1) (f 3 x r w a o) (f 4 (w.reverse++x) r [] a o) := by
  induction w generalizing x with
  | nil=>exact hop (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=none) rfl (.done _)
  | cons b bs ih=>
    have go : action code (f 3 x r (b::bs) a o)=some (ins 3 (.push b) .keep .pop .keep) := rfl
    simpa [List.append_assoc] using hop go (ih (b::x))

private theorem rewind (a x r o : Word) :
    Steps code (a.length+1) (f 14 x r [] a o) (f 0 x (a.reverse++r) [] [] o) := by
  induction a generalizing r with
  | nil=>exact hop (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=none) rfl (.done _)
  | cons b bs ih=>
    have go : action code (f 14 x r [] (b::bs) o)=some (ins 14 .keep (.push b) .keep .pop) := rfl
    simpa [List.append_assoc] using hop go (ih (b::r))

private theorem emitKey (x r a o : Word) :
    Steps code (2*x.length+1) (f 11 x r [] a o) (f 14 [] r [] a ((record x).reverse++o)) := by
  induction x generalizing o with
  | nil=>exact hop (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=some false) rfl (.done _)
  | cons b bs ih=>
    have p:=hop (q:=11) (p:=12) (x:=b::bs) (r:=r) (a:=a) (w:=[]) (o:=o)
      (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=some true) rfl
      (hop (p:=11) (j:=.pop) (k:=.keep) (l:=.keep) (h:=.keep) (b:=some b) rfl (ih (b::true::o)))
    convert p using 1; simp [record,List.append_assoc]

private theorem skipKey (x r a o : Word) :
    Steps code (x.length+1) (f 13 x r [] a o) (f 14 [] r [] a o) := by
  induction x with
  | nil=>exact hop (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=none) rfl (.done _)
  | cons b bs ih=>
    have go : action code (f 13 (b::bs) r [] a o)=some (ins 13 .pop .keep .keep .keep) := rfl
    exact hop go ih

private def answer (keep : Bool) (x o : Word) : Word :=
  if keep then (record x).reverse++o else o

private theorem settle (keep : Bool) (x r a o : Word) :
    ∃ n,n≤2*x.length+a.length+2 ∧
      Steps code n (f (if keep then 11 else 13) x r [] a o)
        (f 0 [] (a.reverse++r) [] [] (answer keep x o)) := by
  cases keep with
  | false=>
    exact ⟨_,by omega,RegisterLink.append _ (skipKey x r a o) (rewind a [] r o)⟩
  | true=>
    exact ⟨_,by omega,RegisterLink.append _ (emitKey x r a o) (rewind a [] r _)⟩

private theorem search (vs : List Word) (x a o : Word) :
    ∃ n,n≤4*(bank vs).length+a.length+2*x.length+3 ∧
      Steps code n (f 4 x (bank vs) [] a o)
        (f 0 [] (a.reverse++bank vs) [] [] (answer (!(vs.contains x)) x o)) := by
  induction vs generalizing a with
  | nil=>
    obtain ⟨n,d,p⟩:=settle true x [] a o
    have go : action code (f 4 x [] [] a o)=some (quiet 11) := rfl
    exact ⟨n+1,by simp [bank];omega,hop go p⟩
  | cons v vs ih=>
    let tail:=bank vs
    have go : action code (f 4 x (bank (v::vs)) [] a o)=some (quiet (tag true)) := by cases v <;> rfl
    obtain ⟨t,dt,pt⟩:=trial v x [] tail a o true
    have path := hop go pt
    have size : (bank (v::vs)).length=2*v.length+1+(bank vs).length := by
      change (record v++bank vs).length=_;rw [List.length_append,Bootstrap.record_size]
    have alen : ((record v).reverse++a).length=2*v.length+1+a.length := by simp [Bootstrap.record_size]
    have recovered : ((record v).reverse++a).reverse++tail=a.reverse++bank (v::vs) := by
      simp [bank,tail,List.append_assoc]
    by_cases h : x=v
    · subst v
      obtain ⟨n,d,p⟩:=settle false x tail ((record x).reverse++a) o
      simp only [List.length_nil] at dt
      refine ⟨t+1+n,?_,?_⟩
      · omega
      · simp [last] at path
        rw [recovered] at p
        simpa using RegisterLink.append _ path p
    · obtain ⟨n,d,p⟩:=ih ((record v).reverse++a)
      simp only [List.length_nil] at dt
      refine ⟨t+1+n,?_,?_⟩
      · omega
      · have neg : (x==v)=false := beq_eq_false_iff_ne.mpr h
        simp only [Bool.true_and,neg,last,Bool.false_eq_true,ite_false,List.reverse_nil,List.nil_append] at path
        simpa [List.contains_cons,h,Ne.symm h,bank,tail,List.append_assoc] using RegisterLink.append _ path p

theorem dictionary_steps (vs : List Word) (o : Word) :
    ∃ n,n≤12*(bank vs).length*((bank vs).length+1) ∧
      Steps code n (f 0 [] (bank vs) [] [] o) (f 0 [] [] [] [] ((bank vs.dedup).reverse++o)) := by
  induction vs generalizing o with
  | nil=>exact ⟨0,by decide,.done _⟩
  | cons v vs ih=>
    have gt : action code (f 0 [] (bank (v::vs)) [] [] o)=some (quiet 1) := by cases v <;> rfl
    have read:=hop gt (readKey v [] (bank vs) [] o)
    have rev:=reverseKey v.reverse [] (bank vs) [] o
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at rev
    simp only [List.append_nil] at read
    have prep:=RegisterLink.append _ read rev
    obtain ⟨n,d,p⟩:=search vs v [] o
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero] at p d
    have one:=RegisterLink.append _ prep p
    obtain ⟨t,dt,tail⟩:=ih (answer (!(vs.contains v)) v o)
    have all:=RegisterLink.append _ one tail
    refine ⟨2*v.length+1+1+(v.length+1)+n+t,?_,?_⟩
    · have sz : (bank (v::vs)).length=2*v.length+1+(bank vs).length := by
        change (record v++bank vs).length=_;rw [List.length_append,Bootstrap.record_size]
      rw [sz]
      nlinarith only [d,dt,Nat.zero_le (v.length*(bank vs).length),Nat.zero_le (v.length^2)]
    · by_cases h : v∈vs
      · simpa [h,answer,List.dedup_cons_of_mem h] using all
      · simpa [h,answer,List.dedup_cons_of_notMem h,bank,List.append_assoc] using all

open TMCall TMCompile TMStep TMProgram FaceCost
def runtime : P := .times (.k 12) (.times .var (.plus .var (.k 1)))
def machine := Driver.machine (k:=2) code runtime

theorem realize {s k : ℕ} (g : Code s (k+2)) (clock : P) (x r : Word)
    {n : ℕ} {z : Frame s (k+2)}
    (d : n≤clock.atN (x.length+r.length))
    (path : Steps g n (Driver.first s k x r) z) (stop : action g z=none) :
    (execute (Driver.machine g clock) x r).val=z.outRev.reverse := by
  let m:=x.length+r.length
  let load:=Driver.loading k
  obtain ⟨t,ht,boot⟩:=Driver.start_ok s k x r
  obtain ⟨u,hu,ok⟩:=program_ok g path stop
  have room : regBits (Driver.first s k x r)+n+1≤load.atN m+clock.atN m+1 := by
    change t+_≤load.atN m at ht
    change n≤clock.atN m at d
    omega
  have elapsed : u≤(work s (k+2) (1+2*(k+2))+2)*(load.atN m+clock.atN m+1)^2 :=
    (hu.trans (quadratic s (k+2) n _)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 2))
  have fits : t+(u+1)≤(budget s (k+2) load clock).atN m := by
    change t+_≤load.atN m at ht
    simp only [budget,P.atN,powP_at];omega
  let prog:=seq (Bootstrap.boot k) (TMProgram.program g)
  let p:=Driver.machine g clock
  have all:=boot.seq ok
  have initial : tapeMatch (start p x r) ⟨x,r,[],[]⟩ :=
    ⟨StackTape.load_rep _,StackTape.load_rep _,StackTape.load_rep _,rfl⟩
  obtain ⟨_,run,halt,shape⟩:=all (start p x r) rfl initial
  have L:=run_clock prog.control (degree (budget s (k+2) load clock)) x r run halt (fits.trans (degree_bounds _ _))
  exact L.trans (congrArg List.reverse shape.2.2.2)

theorem execute_dictionary (vs : List Word) :
    (execute machine (bank vs) []).val=bank vs.dedup := by
  obtain ⟨n,d,p⟩:=dictionary_steps vs []
  simp only [List.append_nil] at p
  have first_eq : Driver.first 14 2 (bank vs) []=f 0 [] (bank vs) [] [] [] := by
    apply congrArg (fun words=>(⟨0,words,[]⟩ : Frame 14 4));funext j;fin_cases j <;> rfl
  rw [←first_eq] at p
  have stop : action code (f 0 [] [] [] [] (bank vs.dedup).reverse)=none := rfl
  have dn : n≤runtime.atN ((bank vs).length+([]:Word).length) := by
    simpa [runtime,P.atN,Nat.mul_assoc] using d
  have eq:=realize code runtime (bank vs) [] dn p stop
  exact eq.trans (List.reverse_reverse _)
private theorem bits_inj : Function.Injective Nat.bits := by
  intro a b h
  have read (n:ℕ) : n.bits.foldr Nat.bit 0=n := by
    induction n using Nat.binaryRec' with
    | zero=>rfl
    | bit b n nz ih=>simp [Nat.bits_append_bit n b nz,ih]
  simpa only [read] using congrArg (List.foldr Nat.bit 0) h

theorem execute_names (xs : List ℕ) :
    (execute machine (Words.encode xs) []).val=Words.encode xs.dedup := by
  rw [←GraphSearch.bank_bits,execute_dictionary,←GraphSearch.bank_bits]
  congr 1
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    by_cases h : x∈xs
    · have hm : x.bits∈xs.map Nat.bits := List.mem_map_of_mem h
      simp [List.dedup_cons_of_mem h,List.dedup_cons_of_mem hm,ih]
    · have hm : x.bits∉xs.map Nat.bits := by
        intro hh;obtain ⟨y,hy,e⟩:=List.mem_map.mp hh;exact h (bits_inj e ▸ hy)
      simp [List.dedup_cons_of_notMem h,List.dedup_cons_of_notMem hm,ih]

theorem agrees_with_dictionary (xs : List ℕ) (w : ℕ) (cap : xs.length≤w)
    (fit : ∀ x∈xs,x.bits.length≤w) :
    (execute machine (Words.encode xs) []).val =
      Words.encode (GridSparseLabelBits.dictionary w xs).val := by
  rw [execute_names,(GridSparseLabelBits.dictionary_spec w xs cap fit).1]

def sparseNames := Compose.machine SyntaxFilter.machine machine

theorem names_from_edges (x : Word) :
    (execute sparseNames x []).val =
      Words.encode (GridSparseLabels.names (ClassesEncoding.decode x).val.1) := by
  rw [sparseNames,Compose.exact_result,SyntaxFilter.endpoints,execute_names]
  rfl

end MostLikelyDelaunay.FrontDictionary

-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.FrontDictionary
import MostLikelyDelaunay.RegisterLayout

namespace MostLikelyDelaunay.FrontBatch
open WordMachine Registers TMTable StackTape
open TMRegisterScan (record bank)
open FrontDictionary (probeCode probeFrame lift_steps)

private def slots : RegisterLayout.Layout 4 5 :=
  ⟨Fin.succ,Fin.cases none some,fun _=>rfl⟩
private def f (q : State 14) (input x r w a o : Word) : Frame 14 5 :=
  ⟨q,![input,r,x,w,a],o⟩
private def ins (q : State 14) (input x r w a : Op) (emit : Cell := none) : Instruction 14 5 :=
  ⟨q,![input,r,x,w,a],emit⟩
private def quiet (q : State 14) := ins q .keep .keep .keep .keep .keep

def code : Code 14 5 := fun q h=>
  if 5≤q.val ∧ q.val≤10 then RegisterLayout.place slots probeCode q h
  else
    let inp:=h 0; let r:=h 1; let x:=h 2; let w:=h 3; let a:=h 4
    match q.val with
    | 0=>inp.map (fun _=>quiet 1)
    | 1=>inp.map (fun b=>ins (if b then 2 else 3) .pop .keep .keep .keep .keep)
    | 2=>inp.map (fun b=>ins 1 .pop .keep .keep (.push b) .keep)
    | 3=>some (match w with | none=>quiet 11 | some b=>ins 3 .keep (.push b) .keep .pop .keep)
    | 4=>some (ins 11 .keep .keep .keep .keep .keep (some true))
    | 11=>some (quiet (if r.isNone then 13 else 5))
    | 13=>some (match x with | none=>ins 14 .keep .keep .keep .keep .keep (some false) | some _=>ins 13 .keep .pop .keep .keep .keep)
    | 14=>some (match a with | none=>quiet 0 | some b=>ins 14 .keep .keep (.push b) .keep .pop)
    | _=>none

private def put (b : Cell) (o : Word) := match b with | some c=>c::o | none=>o
private theorem hop {q p : State 14} {input x r w a o : Word} {i j k l h : Op} {b : Cell} {n : ℕ}
    {z : Frame 14 5} (go : action code (f q input x r w a o)=some (ins p i j k l h b))
    (rest : Steps code n (f p (i.apply input) (j.apply x) (k.apply r) (l.apply w) (h.apply a) (put b o)) z) :
    Steps code (n+1) (f q input x r w a o) z := by
  apply Steps.more go
  have hw : (fun v=>((ins p i j k l h b).ops v).apply ((f q input x r w a o).words v)) =
      ![i.apply input,k.apply r,j.apply x,l.apply w,h.apply a] := by funext v;fin_cases v <;> rfl
  unfold advance;rw [hw];cases b <;> exact rest

private theorem region (q : State 14) (inp x r w a o : Word) :
    RegisterLayout.region slots (probeFrame q x r w a o) (fun _=>inp)=f q inp x r w a o := by
  apply congrArg (fun words=>(⟨q,words,o⟩ : Frame 14 5));funext j;fin_cases j <;> rfl

private theorem probe (input x v r a o : Word) :
    ∃ n,n≤3*v.length+2 ∧ Steps code n (f 5 input x (record v++r) [] a o)
      (f (if x=v then 13 else 4) input x r [] ((record v).reverse++a) o) := by
  obtain ⟨n,d,p⟩:=FrontDictionary.probe v x r a o
  have lifted:=RegisterLayout.path slots probeCode (fun _=>input) p
  have sub : ∀ q hs i,RegisterLayout.place slots probeCode q hs=some i→code q hs=some i := by
    intro q hs i hi
    by_cases h : 5≤q.val ∧ q.val≤10
    · simpa only [code,ite_eq_left h] using hi
    · simp [RegisterLayout.place,probeCode,h] at hi
  exact ⟨n,d,by simpa only [region] using lift_steps sub lifted⟩

private theorem readKey (v w input r o : Word) :
    Steps code (2*v.length+1) (f 1 (record v++input) [] r w [] o) (f 3 input [] r (v.reverse++w) [] o) := by
  induction v generalizing w with
  | nil=>exact hop (i:=.pop) (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=none) rfl (.done _)
  | cons b vs ih=>
    have p:=hop (q:=1) (p:=2) (x:=[]) (input:=record (b::vs)++input) (r:=r) (w:=w) (a:=[]) (o:=o)
      (i:=.pop) (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=none) rfl
      (hop (p:=1) (i:=.pop) (j:=.keep) (k:=.keep) (l:=.push b) (h:=.keep) (b:=none) rfl (ih (b::w)))
    convert p using 1; simp [List.append_assoc]

private theorem reverseKey (input w x r o : Word) :
    Steps code (w.length+1) (f 3 input x r w [] o) (f 11 input (w.reverse++x) r [] [] o) := by
  induction w generalizing x with
  | nil=>exact hop (i:=.keep) (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=none) rfl (.done _)
  | cons b bs ih=>
    have go : action code (f 3 input x r (b::bs) [] o)=some (ins 3 .keep (.push b) .keep .pop .keep) := rfl
    simpa [List.append_assoc] using hop go (ih (b::x))

private theorem rewind (input a r o : Word) :
    Steps code (a.length+1) (f 14 input [] r [] a o) (f 0 input [] (a.reverse++r) [] [] o) := by
  induction a generalizing r with
  | nil=>exact hop (i:=.keep) (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=none) rfl (.done _)
  | cons b bs ih=>
    have go : action code (f 14 input [] r [] (b::bs) o)=some (ins 14 .keep .keep (.push b) .keep .pop) := rfl
    simpa [List.append_assoc] using hop go (ih (b::r))

private theorem skipKey (input x r a o : Word) :
    Steps code (x.length+1) (f 13 input x r [] a o) (f 14 input [] r [] a (false::o)) := by
  induction x with
  | nil=>exact hop (i:=.keep) (j:=.keep) (k:=.keep) (l:=.keep) (h:=.keep) (b:=some false) rfl (.done _)
  | cons b bs ih=>
    have go : action code (f 13 input (b::bs) r [] a o)=some (ins 13 .keep .pop .keep .keep .keep) := rfl
    exact hop go ih

private theorem search (vs : List Word) (input x a o : Word) :
    ∃ n,n≤5*(bank vs).length+a.length+x.length+3 ∧
      Steps code n (f 11 input x (bank vs) [] a o)
        (f 0 input [] (a.reverse++bank vs) [] [] (false::(List.replicate (vs.idxOf x) true ++ o))) := by
  induction vs generalizing a o with
  | nil=>
    have go : action code (f 11 input x [] [] a o)=some (quiet 13) := rfl
    have both:=RegisterLink.append _ (skipKey input x [] a o) (rewind input a [] (false::o))
    exact ⟨_,by simp [bank];omega,hop go both⟩
  | cons v vs ih=>
    let tail:=bank vs
    have go : action code (f 11 input x (bank (v::vs)) [] a o)=some (quiet 5) := by cases v <;> rfl
    obtain ⟨t,dt,pr⟩:=probe input x v tail a o
    have path:=hop go pr
    have size : (bank (v::vs)).length=2*v.length+1+(bank vs).length := by
      change (record v++bank vs).length=_;rw [List.length_append,Bootstrap.record_size]
    have alen : ((record v).reverse++a).length=2*v.length+1+a.length := by simp [Bootstrap.record_size]
    have recovered : ((record v).reverse++a).reverse++tail=a.reverse++bank (v::vs) := by
      simp [bank,tail,List.append_assoc]
    by_cases h : x=v
    · subst v
      have skip:=skipKey input x tail ((record x).reverse++a) o
      have back:=rewind input ((record x).reverse++a) tail (false::o)
      rw [recovered] at back
      simp only [ite_true] at path
      have all:=RegisterLink.append _ path (RegisterLink.append _ skip back)
      exact ⟨t+1+(x.length+1+(((record x).reverse++a).length+1)),by omega,by simpa using all⟩
    · simp only [ite_eq_right h] at path
      have bump : action code (f 4 input x tail [] ((record v).reverse++a) o)=some (ins 11 .keep .keep .keep .keep .keep (some true)) := rfl
      obtain ⟨n,d,p⟩:=ih ((record v).reverse++a) (true::o)
      have all:=RegisterLink.append _ path (hop bump p)
      have more (m : ℕ) : List.replicate (m+1) true ++ o = List.replicate m true ++ true::o := by
        rw [←List.replicate_append_replicate,List.append_assoc];rfl
      refine ⟨t+1+(n+1),by omega,?_⟩
      simpa [h,Ne.symm h,more,bank,tail,List.append_assoc] using all

def unaryBank (vs : List ℕ) : Word := vs.flatMap (fun n=>List.replicate n true ++ [false])

theorem rank_steps (vals keys : List Word) (o : Word) :
    ∃ n,n≤14*(bank vals).length*((bank vals).length+(bank keys).length+1) ∧
      Steps code n (f 0 (bank vals) [] (bank keys) [] [] o)
        (f 0 [] [] (bank keys) [] [] ((unaryBank (vals.map keys.idxOf)).reverse++o)) := by
  induction vals generalizing o with
  | nil=>exact ⟨0,by simp [bank],.done _⟩
  | cons v vs ih=>
    have enter : action code (f 0 (bank (v::vs)) [] (bank keys) [] [] o)=some (quiet 1) := by cases v <;> rfl
    have read:=hop enter (readKey v [] (bank vs) (bank keys) o)
    have rev:=reverseKey (bank vs) v.reverse [] (bank keys) o
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at rev
    simp only [List.append_nil] at read
    have prep:=RegisterLink.append _ read rev
    obtain ⟨n,d,p⟩:=search keys (bank vs) v [] o
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero] at p d
    have one:=RegisterLink.append _ prep p
    obtain ⟨t,dt,along⟩:=ih (false::(List.replicate (keys.idxOf v) true++o))
    have all:=RegisterLink.append _ one along
    refine ⟨2*v.length+1+1+(v.length+1)+n+t,?_,?_⟩
    · have sz : (bank (v::vs)).length=2*v.length+1+(bank vs).length := by
        change (record v++bank vs).length=_;rw [List.length_append,Bootstrap.record_size]
      rw [sz]
      nlinarith only [d,dt,Nat.zero_le (v.length*(bank vs).length),Nat.zero_le (v.length*(bank keys).length),Nat.zero_le (v.length^2)]
    · simpa [unaryBank,List.append_assoc] using all

open FaceCost
def runtime : P := .times (.k 14) (.times .var (.plus .var (.k 1)))
def machine := Driver.machine (k:=3) code runtime

theorem run (vals keys : List Word) :
    (execute machine (bank vals) (bank keys)).val=unaryBank (vals.map keys.idxOf) := by
  obtain ⟨n,d,p⟩:=rank_steps vals keys []
  simp only [List.append_nil] at p
  have first_eq : Driver.first 14 3 (bank vals) (bank keys)=f 0 (bank vals) [] (bank keys) [] [] [] := by
    apply congrArg (fun words=>(⟨0,words,[]⟩ : Frame 14 5));funext j;fin_cases j <;> rfl
  rw [←first_eq] at p
  have stop : action code (f 0 [] [] (bank keys) [] [] (unaryBank (vals.map keys.idxOf)).reverse)=none := rfl
  have dn : n≤runtime.atN ((bank vals).length+(bank keys).length) := by
    simp only [runtime,P.atN]
    nlinarith only [d,Nat.zero_le ((bank vals).length*(bank keys).length),Nat.zero_le ((bank keys).length^2),Nat.zero_le (bank keys).length]
  have eq:=FrontDictionary.realize code runtime _ _ dn p stop
  exact eq.trans (List.reverse_reverse _)

def compactEdges := Compose.machine SyntaxFilter.machine
  (KeepLeft.machine FrontDictionary.machine machine)

theorem compact_fields (x : Word) :
    let raw:=(ClassesEncoding.decode x).val.1
    (execute compactEdges x []).val=
      unaryBank ((GridSparseLabelBits.fields raw).map (GridSparseLabels.names raw).idxOf) := by
  rw [compactEdges,Compose.exact_result,SyntaxFilter.endpoints,KeepLeft.exact_result,
    FrontDictionary.execute_names,←GraphSearch.bank_bits,←GraphSearch.bank_bits,run]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro v _
  exact FrontRank.word_index _ _

theorem compact_arcs (x : Word) :
    let raw:=(ClassesEncoding.decode x).val.1
    (execute compactEdges x []).val =
      unaryBank (GridSparseLabelBits.fields (GridSparseLabelBits.compress raw).val.2) := by
  rw [compact_fields]
  let raw:=(ClassesEncoding.decode x).val.1
  let f (p : GridEdgeListProducer.Arc) := ((GridSparseLabels.names raw).idxOf p.1,(GridSparseLabels.names raw).idxOf p.2)
  have eq : (GridSparseLabelBits.compress raw).val.2=raw.map f := by
    rw [(GridSparseLabelBits.compressed raw).1]
    change (raw.attach.map (GridSparseLabels.ends raw)).map _=raw.map f
    rw [List.map_map]
    change raw.attach.map (f ∘ Subtype.val)=raw.map f
    rw [←List.map_map,List.attach_map_subtype_val]
  change unaryBank ((GridSparseLabelBits.fields raw).map (GridSparseLabels.names raw).idxOf)=
    unaryBank (GridSparseLabelBits.fields (GridSparseLabelBits.compress raw).val.2)
  rw [eq]
  simp [GridSparseLabelBits.fields,List.map_flatMap,List.flatMap_map,f]

end MostLikelyDelaunay.FrontBatch

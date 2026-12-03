-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Numerals
import MostLikelyDelaunay.GraphRecords
import MostLikelyDelaunay.GraphFields
import MostLikelyDelaunay.KeepLeft
import MostLikelyDelaunay.OracleAssembly

namespace MostLikelyDelaunay.SyntaxFilter
open WordMachine TMRegisterScan TMTable Stacks StackTape
open ClassesEncoding GridSparseLabelBits GridEdgeListProducer

private theorem parses {w : Word} {ns : List ℕ} (h : Words.parse w=some ns) :
    ∃ vs : List Word,w=bank vs ∧ ns=vs.map (List.foldr Nat.bit 0) := by
  induction w using Words.parse.induct generalizing ns with
  | case1=>exact ⟨[],rfl,(Option.some.inj h).symm⟩
  | case2 w ih=>
    cases eq:Words.parse w with
    | none=>simp [Words.parse,eq] at h
    | some ys=>
      obtain ⟨vs,hv,rfl⟩:=ih eq
      simp only [Words.parse,eq,Option.map_some,Option.some.injEq] at h
      exact ⟨[]::vs,by rw [hv];rfl,h.symm⟩
  | case3=>contradiction
  | case4 b ws ih=>
    cases eq:Words.parse ws with
    | none=>rw [Words.parse,eq] at h;contradiction
    | some ys=>
      cases ys with
      | nil=>rw [Words.parse,eq] at h;contradiction
      | cons y ys=>
        obtain ⟨vs,v,e⟩:=ih eq
        cases vs with
        | nil=>contradiction
        | cons d ds=>
          have p := List.cons.inj e
          rw [Words.parse,eq] at h
          change some (Nat.bit b y::ys)=some ns at h
          exact ⟨(b::d)::ds,by rw [v];rfl,by rw [←Option.some.inj h,p.1,p.2];rfl⟩

private theorem pair_inv (ns : List ℕ) {es : List Arc} (h : (pairs ns).val=some es) :
    ns=fields es := by
  induction ns using pairs.induct generalizing es with
  | case1=>cases h;rfl
  | case2=>contradiction
  | case3 a b ns ih=>
    change (Option.map (fun zs=> (a,b)::zs) (pairs ns).val)=some es at h
    cases eq:(pairs ns).val with
    | none=>simp [eq] at h
    | some es'=>simp [eq] at h;subst es;rw [ih eq];rfl

def filterCode : Code 0 := fun (_,x,r,_)=>do
  if r != some true then none else
    let b←x
    some ⟨0,.pop,.keep,.keep,some b⟩

private theorem copy (x o : Word) : Steps filterCode x.length ⟨0,x,[true],[],o⟩
    ⟨0,[],[true],[],x.reverse++o⟩ := by
  induction x generalizing o with
  | nil=>exact .done _
  | cons b bs ih=>
    have z:=Steps.more (g:=filterCode) (f:=⟨0,b::bs,[true],[],o⟩)
      (i:=⟨0,.pop,.keep,.keep,some b⟩) rfl (ih (b::o))
    simpa [List.append_assoc] using z

def filterM := compile (control filterCode) 2

private theorem yes (x : Word) : (execute filterM x [true]).val=x := by
  have z:=copy x []
  rw [List.append_nil] at z
  have e:=execute_stack filterCode 2 x [true] z rfl (by simp; nlinarith only [Nat.zero_le (x.length^2)])
  simpa [filterM] using e

private theorem off_of_singleton {xs : Word} {b : Bool} (one : xs=[b]) (bad : xs≠[true]) : xs=[false] := by
  cases b <;> simp_all

private theorem no (x : Word) : (execute filterM x [false]).val=[] := by
  apply execute_stack filterCode 2 x [false] (Steps.done _) (by rfl) (by simp)

def validInput := KeepLeft.machine GraphRecords.machine filterM
def digitsM := Compose.machine (GraphFields.machine false) Numerals.machine
def machine := Compose.machine validInput digitsM

theorem endpoints (x : Word) : (execute machine x []).val=
    Words.encode (fields (decode x).val.1) := by
  rw [machine,Compose.exact_result,validInput,KeepLeft.exact_result]
  by_cases rec : GraphRecords.Record x
  · rw [(GraphRecords.accepts_iff x []).2 rec,yes,digitsM,Compose.exact_result]
    obtain ⟨k,ns,es,read,pair⟩:=rec
    have de : (decode x).val=(es,k) := by simp [decode,unpack,read,pair]
    obtain ⟨vs,hv,hns⟩:=parses (Words.read_value _ ▸ (GraphFields.values x k ns [] read).2)
    rw [hv,Numerals.canonical_fields,←hns,de,←pair_inv ns pair]
  · have bad:=mt (GraphRecords.accepts_iff x []).mp rec
    have off:=off_of_singleton (GraphRecords.execute_value x []) bad
    rw [off,no,digitsM,Compose.exact_result,GraphFields.execute_split]
    change (execute Numerals.machine (bank []) []).val=_
    rw [Numerals.canonical_fields,GraphRecords.rejected_default x [] bad]
    rfl

end MostLikelyDelaunay.SyntaxFilter

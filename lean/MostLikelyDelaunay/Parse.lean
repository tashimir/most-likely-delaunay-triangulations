-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.Groups
import MostLikelyDelaunay.FrontDictionary

namespace MostLikelyDelaunay.Parse
open WordMachine TMRegisterScan LayoutCode BinaryOps
open Groups ClassesEncoding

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

theorem binary_list (ns : List ℕ) : enc (ns.map N.mk)=Words.encode ns := by
  rw [←GraphSearch.bank_bits]
  change CompileLists.pack _ _=_
  simp [CompileLists.pack,bank,List.flatMap_map,Function.comp_def]
  rfl

theorem canonical {w : Word} {ns : List ℕ} (h : (Words.read w).val=some ns) :
    (execute Numerals.machine w []).val=enc (ns.map N.mk) := by
  obtain ⟨vs,rfl,rfl⟩:=parses ((Words.read_value _).symm.trans h)
  rw [Numerals.canonical_fields,binary_list]

private theorem triples_inverse (ns : List ℕ) {fs} (h : (FaceWire.triples ns).val=some fs) :
    ns=FaceWire.fields fs := by
  induction ns using FaceWire.triples.induct generalizing fs with
  | case1=>cases h;rfl
  | case2=>contradiction
  | case3=>contradiction
  | case4 a b c ns ih=>
    change (Option.map (fun tail=>(a,b,c)::tail) (FaceWire.triples ns).val)=some fs at h
    cases e:(FaceWire.triples ns).val with
    | none=>simp [e] at h
    | some tail=>simp [e] at h;subst fs;rw [ih e];rfl

def faceMachine := Compose.machine Numerals.machine faces.tm
theorem faces_ok (w : Word) {fs} (h : (FaceWire.decode w).val=some fs) :
    (execute faceMachine w []).val=enc (fs.map fbin) := by
  cases e:(Words.read w).val with
  | none=>simp [FaceWire.decode,e,FaceWire.unpack] at h
  | some ns=>
    have t : (FaceWire.triples ns).val=some fs := by simpa [FaceWire.decode,e,FaceWire.unpack] using h
    rw [triples_inverse ns t] at e
    rw [faceMachine,Compose.exact_result,canonical e,faces.run,faces_value]

def edgeMachine := Compose.machine SyntaxFilter.machine edges.tm
theorem edges_ok (w : Word) : (execute edgeMachine w []).val=enc ((decode w).val.1.map ebin) := by
  rw [edgeMachine,Compose.exact_result,SyntaxFilter.endpoints,←binary_list,edges.run,edges_value]

private def firstNumber := Compose.machine (GraphFields.machine true) (Compose.machine Numerals.machine (LayoutIndex.hd (N.mk 0)).tm)
def threshold := CompileSelect.choose GraphRecords.machine firstNumber (EmptyMachine.fixed (enc (N.mk 1)))

theorem threshold_ok (w : Word) : (execute threshold w []).val=enc (N.mk (decode w).val.2) := by
  by_cases h:GraphRecords.Record w
  · obtain ⟨k,ns,es,read,pair⟩:=h
    have yes := (GraphRecords.accepts_iff w []).2 ⟨k,ns,es,read,pair⟩
    have d : (decode w).val=(es,k) := by simp [decode,unpack,read,pair]
    rw [threshold,CompileSelect.selected _ _ _ _ true yes,ite_eq_left rfl,d,firstNumber,
      Compose.exact_result,Compose.exact_result,canonical (GraphFields.values _ _ _ [] read).1,(LayoutIndex.hd (N.mk 0)).run]
    rfl
  · have bad:=mt (GraphRecords.accepts_iff w []).mp h
    have no : (execute GraphRecords.machine w []).val=[false] := by
      have z:=GraphRecords.execute_value w []
      obtain ⟨b, one⟩ : ∃ b : Bool,(execute GraphRecords.machine w []).val=[b] := ⟨_,z⟩
      cases b <;> simp_all
    rw [threshold,CompileSelect.selected _ _ _ _ false no,ite_eq_right (by decide),EmptyMachine.fixed_ok,GraphRecords.rejected_default w [] bad]

end MostLikelyDelaunay.Parse

-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.Catalogue
import MostLikelyDelaunay.PolynomialBudget
import MostLikelyDelaunay.CollapseCompiler

namespace MostLikelyDelaunay.EndpointGeometry
open WordMachine ClassesEncoding StackTape Stacks TMTable
open GridEdgeListProducer GridSparseLabelBits SingleConstruction PolynomialBounds SingleSchedule

def EndpointsCode (F : Constants) (d : ℕ) (p : Machine) : Prop :=
  ∀ es : List Arc,Degree es → Simple es → Planar es →
    (execute p (Words.encode (fields es)) []).val=Catalogue.target F d es

private def addHeader : Code 1 := fun (q,x,_,_)=>if q=0 then
    some ⟨1,.keep,.keep,.keep,some false⟩ else x.map (fun b=>⟨1,.pop,.keep,.keep,some b⟩)

private theorem copied (x o : Word) : Steps addHeader x.length ⟨1,x,[],[],o⟩
    ⟨1,[],[],[],x.reverse++o⟩ := by
  induction x generalizing o with
  | nil=>exact .done _
  | cons b bs ih=>
    have z:=Steps.more (g:=addHeader) (f:=⟨1,b::bs,[],[],o⟩)
      (i:=⟨1,.pop,.keep,.keep,some b⟩) rfl (ih (b::o))
    simpa [List.append_assoc] using z

def prefixZero := compile (control addHeader) 2
theorem prefix_zero (w : Word) : (execute prefixZero w []).val=false::w := by
  have z:=Steps.more (g:=addHeader) (f:=initial 1 w []) (i:=⟨1,.keep,.keep,.keep,some false⟩) rfl (copied w [false])
  have e:=execute_stack addHeader 2 w [] z rfl (by simp;nlinarith only [Nat.zero_le (w.length^2)])
  simpa [prefixZero] using e

theorem from_endpoints {F d p} (h : EndpointsCode F d p) :
    OracleAssembly.GeometryCode F d (Compose.machine SyntaxFilter.machine p) := by
  intro w valid
  rw [Compose.exact_result,SyntaxFilter.endpoints]
  exact h _ valid.1 valid.2.1 valid.2.2

theorem to_endpoints {F d p} (h : OracleAssembly.GeometryCode F d p) :
    EndpointsCode F d (Compose.machine prefixZero p) := by
  intro es deg simple planar
  rw [Compose.exact_result,prefix_zero]
  have e:=ClassesEncoding.round_trip es 0
  have legal : Legal (ClassesEncoding.encode es 0) := by
    unfold Legal;rw [e];exact ⟨deg,simple,planar⟩
  change (execute p (encode es 0) []).val=QueryWriter.coordList (RepeatedConstruction.prepare F d es).val.1
  simpa only [e] using h _ legal

theorem uniform_equivalence (F : Constants) (d : ℕ) :
    (∃ m,OracleAssembly.GeometryCode F d m) ↔ ∃ m,EndpointsCode F d m :=
  ⟨fun ⟨_,h⟩=>⟨_,to_endpoints h⟩,fun ⟨_,h⟩=>⟨_,from_endpoints h⟩⟩

theorem output_bits (F : Constants) (d : ℕ) : ∃ A k : ℕ,∀ w : Word,Legal w →
    (Catalogue.target F d (decode w).val.1).length≤A*(w.length+1)^k := by
  obtain ⟨p,actual⟩:=Runtime.wire F d
  obtain ⟨q,read⟩:=decode_bound
  obtain ⟨A,k,bound⟩:=(FaceCost.P.comp p q).power
  refine ⟨A,k,fun w legal=>?_⟩
  let x:Input:=(⟨(decode w).val.1,legal.1,legal.2.1,legal.2.2⟩,(decode w).val.2)
  have size_le : size x≤q.atN w.length := by
    have h:=read w
    change dataSize (decode w).val+(decode w).cost≤_ at h
    exact (Nat.le_add_right _ _).trans h
  rw [Catalogue.target,QueryWriter.size_exact]
  exact (actual x).trans ((p.monotone size_le).trans (bound _))

end MostLikelyDelaunay.EndpointGeometry

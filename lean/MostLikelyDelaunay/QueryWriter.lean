-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.QueryDigits

namespace MostLikelyDelaunay.QueryWriter
open WordMachine TMCall TMBranch QueryDigits TMRegisterScan
open GridCurves CompletionBudget

def signedInput (q : ℚ) : Word :=
  decide (q.num<0)::(record (binary q.num.natAbs)++record (binary q.den))

def pairInput (p : Point) := true::(signedInput p.1++signedInput p.2)
def coordList : List Point→Word
  | []=>[false]
  | p::ps=>pairInput p++coordList ps

def coordinate := seq (seq tag writer) writer

theorem write_coordinate (q : ℚ) (tail o : Word) :
    ∃ n,n≤8*(signedInput q).length+12 ∧ Contract coordinate n
      ⟨signedInput q++tail,[],[],o⟩ ⟨tail,[],[],(rational q).reverse++o⟩ := by
  let a:=binary q.num.natAbs
  let b:=binary q.den
  let sign:=decide (q.num<0)
  let first:=sign::o
  let second:=(wire a).reverse++first
  have h:=writes_tag sign (record a++(record b++tail)) o
  have h₁:=writes_digits a (record b++tail) first
  have h₂:=writes_digits b tail second
  have run:=(h.seq h₁).seq h₂
  refine ⟨2+(8*a.length+4+1)+(8*b.length+4+1),?_,?_⟩
  · simp only [signedInput,List.length_cons,List.length_append,Bootstrap.record_size,a,b]
    omega
  · simpa only [coordinate,signedInput,List.cons_append,List.append_assoc,rational,List.reverse_cons,
      List.reverse_append,List.singleton_append,List.nil_append,second,first,a,b,sign,numeral_eq] using run

def pair := seq (seq tag coordinate) coordinate

theorem write_pair (p : Point) (tail o : Word) :
    ∃ n,n≤8*(pairInput p).length+27 ∧ Contract pair n
       ⟨pairInput p++tail,[],[],o⟩ ⟨tail,[],[],(true::(rational p.1++rational p.2)).reverse++o⟩ := by
  have h:=writes_tag true (signedInput p.1++(signedInput p.2++tail)) o
  obtain ⟨a,ha,u⟩:=write_coordinate p.1 (signedInput p.2++tail) (true::o)
  obtain ⟨b,hb,v⟩:=write_coordinate p.2 tail ((rational p.1).reverse++true::o)
  have run:=(h.seq u).seq v
  refine ⟨2+(a+1)+(b+1),?_,?_⟩
  · simp only [pairInput,List.length_cons,List.length_append];omega
  · simpa only [pair,pairInput,List.cons_append,List.append_assoc,List.reverse_cons,List.reverse_append,
      List.singleton_append,List.nil_append] using run

def morePoints (h : Heads) := h.1==some true
def serializer := seq (loop morePoints pair) tag

private theorem walk (ps : List Point) (o : Word) :
    ∃ n,n≤40*(coordList ps).length ∧ Iterates morePoints pair n
      ⟨coordList ps,[],[],o⟩ ⟨[false],[],[],(ps.flatMap (fun p=>true::(rational p.1++rational p.2))).reverse++o⟩ := by
  induction ps generalizing o with
  | nil=>exact ⟨0,by simp,Iterates.done _ rfl⟩
  | cons p ps ih=>
    obtain ⟨a,h₁,one⟩:=write_pair p (coordList ps) o
    obtain ⟨b,h₂,tail⟩:=ih ((true::(rational p.1++rational p.2)).reverse++o)
    have path:=Iterates.more (test:=morePoints) (by rfl) one tail
    refine ⟨a+(b+2),?_,?_⟩
    · have wide:0<(pairInput p).length:=Nat.zero_lt_succ _
      simp only [coordList,List.length_append];omega
    · simpa only [coordList,List.flatMap_cons,List.reverse_append,List.append_assoc] using path

private theorem tape_parts (ps : List Point) :
    tape ps=ps.flatMap (fun p=>true::(rational p.1++rational p.2))++[false] := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>simp only [tape,ih,List.flatMap_cons,List.cons_append,List.append_assoc]

theorem serialize (ps : List Point) (o : Word) :
    ∃ n,n≤40*(coordList ps).length+3 ∧ Contract serializer n
        ⟨coordList ps,[],[],o⟩ ⟨[],[],[],(tape ps).reverse++o⟩ := by
  obtain ⟨n,h,steps⟩:=walk ps o
  have body:=loop_ok _ _ steps
  have done_:=body.seq (writes_tag false [] _)
  refine ⟨n+(2+1),by omega,?_⟩
  simpa only [serializer,tape_parts,List.reverse_append,List.append_assoc,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append] using done_

private theorem coordinate_size (q : ℚ) : (signedInput q).length=qbits q := by
  simp only [signedInput,List.length_cons,List.length_append,Bootstrap.record_size,binary,
    List.length_map,List.length_range,qbits]
  omega

theorem size_exact (ps : List Point) : (coordList ps).length=siteBits ps := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    simp only [coordList,pairInput,List.length_append,List.length_cons,coordinate_size,siteBits,ih]
    omega

theorem native_query (ps : List Point) :
    (execute (TMTable.compile serializer.control 44) (coordList ps) []).val=
      (QueryWire.write ps).val := by
  obtain ⟨n,hn,path⟩:=serialize ps []
  have bound : n≤43*((coordList ps).length+([]:Word).length+1)^1 := by simp;omega
  have h:=output 43 1 path bound
  simpa only [List.append_nil,List.reverse_reverse,QueryWire.write_val] using h

end MostLikelyDelaunay.QueryWriter

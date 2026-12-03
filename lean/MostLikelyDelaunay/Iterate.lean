-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.IterateBuffers

namespace MostLikelyDelaunay.Iterate
open WordMachine Registers TMTable StackTape RegisterLink
open IterateControl IterateBuffers FaceCost

private def per (p : Machine) (k : ℕ) := 3*(SimulatorPipeline.runtime p).atN k+k+7

private theorem transit (p : Machine) (x : Word) (a : Bool) (r : Word) :
    ∃ n≤per p x.length,Steps (code p) n (reg p (gate p 0) (clean x) [] (a::r) [])
      (reg p (gate p 0) (clean (execute p x []).val) [] r []) := by
  obtain ⟨n,v,b,hn,hv,out,hb,path⟩:=step_call p x r
  have enter : Steps (code p) 1 (reg p (gate p 0) (clean x) [] (a::r) []) (reg p (callee p 0) (clean x) [] r []) := by
    apply Steps.more (i:=⟨callee p 0,logical (fun _=>.keep) .keep .pop,none⟩) rfl
    have eq:(fun j=>(logical (fun _=>Op.keep) .keep .pop j).apply (logical (clean x) [] (a::r) j))=logical (clean x) [] r:=by
      funext j;fin_cases j <;> rfl
    unfold advance reg;rw [eq];exact .done _
  obtain ⟨u,hu,wiped⟩:=wipe p _ v b r hv
  have clean_empty : clean []=fun _=>[]:=by funext j;refine Fin.cases rfl (fun _=>rfl) j
  have turned:=reverse p b [] r
  rw [clean_empty,List.append_nil,out] at turned
  exact ⟨_,by unfold per;omega,append _ enter (append _ path (append _ wiped turned))⟩

private theorem endrun (p : Machine) (x : Word) :
    ∃ z, Steps (code p) (1+x.length) (reg p (gate p 0) (clean x) [] [] []) z ∧
      action (code p) z=none ∧ z.outRev.reverse=x := by
  have enter : Steps (code p) 1 (reg p (gate p 0) (clean x) [] [] []) (reg p (gate p 1) (clean x) [] [] []) :=
    .more (i:=⟨gate p 1,fun _=>.keep,none⟩) rfl (.done _)
  exact ⟨_,append _ enter (emit p x []),rfl,by simp [reg]⟩

private theorem path_of_trace (p : Machine) (W : ℕ) (s : ℕ→Word) (r : Word) (j : ℕ)
    (next : ∀ i<r.length,(execute p (s (j+i)) []).val=s (j+i+1))
    (small : ∀ i≤r.length,(s (j+i)).length≤W) :
    ∃ n z,n≤r.length*per p W+(W+1) ∧ Steps (code p) n (reg p (gate p 0) (clean (s j)) [] r []) z ∧
      action (code p) z=none ∧ z.outRev.reverse=s (j+r.length) := by
  induction r generalizing j with
  | nil=>
    obtain ⟨z,run,stop,e⟩:=endrun p (s j)
    have h:=small 0 (by simp)
    exact ⟨_,z,by simpa [Nat.add_comm] using Nat.add_le_add_right (by simpa using h : (s j).length≤W) 1,run,stop,by simpa using e⟩
  | cons a r ih=>
    have b:(s j).length≤W:=by simpa using small 0 (Nat.zero_le _)
    obtain ⟨n,hn,run⟩:=transit p (s j) a r
    rw [show (execute p (s j) []).val=s (j+1) by simpa using next 0 (by simp)] at run
    obtain ⟨m,z,hm,rr,stop,out⟩:=ih (j+1) (fun i hi=>by
      simpa only [Nat.add_right_comm j 1 i,←Nat.add_assoc] using next (i+1) (by simp [hi])) (fun i hi=>by
      simpa only [Nat.add_right_comm j 1 i,←Nat.add_assoc] using small (i+1) (by simp [hi]))
    have pc:per p (s j).length≤per p W:=by unfold per;gcongr;exact (SimulatorPipeline.runtime p).monotone b
    exact ⟨_,z,by rw [List.length_cons,Nat.add_one_mul];omega,append _ run rr,stop,by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using out⟩

def runtime (p : Machine) (W : P) : P := .plus (.times .var
    (.plus (.plus (.times (.k 3) (.comp (SimulatorPipeline.runtime p) W)) W) (.k 7))) (.plus W (.k 1))

def machine (p : Machine) (W : P) := Driver.machine (k:=13) (code p) (runtime p W)

theorem trace (p : Machine) (W : P) (x r : Word) (s : ℕ→Word) (init : s 0=x)
    (next : ∀ i<r.length,(execute p (s i) []).val=s (i+1))
    (small : ∀ i≤r.length,(s i).length≤W.atN (x.length+r.length)) :
    (execute (machine p W) x r).val=s r.length := by
  obtain ⟨n,z,hn,path,stop,answer⟩:=path_of_trace p (W.atN (x.length+r.length)) s r 0
    (by simpa using next) (by simpa using small)
  rw [init] at path
  have first : reg p (gate p 0) (clean x) [] r []=Driver.first _ 13 x r := by
    apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame (size p) 15));funext i;fin_cases i <;> rfl
  rw [first] at path
  let prep:=Driver.loading 13
  let time:=runtime p W
  let input:=x.length+r.length
  have bounded : n≤time.atN input := by
    change n ≤ input*per p (W.atN input)+(W.atN input+1)
    exact hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _)
  obtain ⟨t,ht,boot⟩:=Driver.start_ok (size p) 13 x r
  obtain ⟨u,hu,program⟩:=TMProgram.program_ok (code p) path stop
  have room : TMStep.regBits (Driver.first (size p) 13 x r)+n+1≤prep.atN input+time.atN input+1 := by
    change t+_≤prep.atN input at ht;omega
  have work:= (hu.trans (TMProgram.quadratic _ _ n _)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 2))
  have fits : t+(u+1)≤(TMCompile.budget (size p) 15 prep time).atN input := by
    change t+_≤prep.atN input at ht;simp only [TMCompile.budget,P.atN,powP_at];omega
  have all:=boot.seq program
  let compiled:=machine p W
  have loaded : TMCall.tapeMatch (start compiled x r) ⟨x,r,[],[]⟩ := ⟨load_rep _,load_rep _,load_rep _,rfl⟩
  obtain ⟨h,last,halt,shape⟩:=all (start compiled x r) rfl loaded
  have eq:=run_clock _ _ x r last halt (fits.trans (TMCompile.degree_bounds _ _))
  exact (eq.trans (congrArg List.reverse shape.2.2.2)).trans (by change z.outRev.reverse = _; simpa using answer)

theorem exact_iterate (p : Machine) (W : P) (x r : Word)
    (small : ∀ j≤r.length,(((fun a=>(execute p a []).val)^[j]) x).length≤W.atN (x.length+r.length)) :
    (execute (machine p W) x r).val=((fun a=>(execute p a []).val)^[r.length]) x :=
  trace p W x r _ rfl (fun i _=>(Function.iterate_succ_apply' (fun a : Word=>(execute p a []).val) i x).symm) small

end MostLikelyDelaunay.Iterate

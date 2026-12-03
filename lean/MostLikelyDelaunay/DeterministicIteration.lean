-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Execution
import MostLikelyDelaunay.Iterate

namespace MostLikelyDelaunay.DeterministicIteration
open WordMachine TMTable TMCall TMProgram TMCompile
open TMStep Driver Registers StackTape FaceCost
open IterateControl
open private path_of_trace per from MostLikelyDelaunay.Iterate

def routine (p : Machine) := seq (Bootstrap.boot 13) (program (code p))

theorem computes (p : Machine) :
    ∃ C d : ℕ,∀ (x r : Word) (f : ℕ → Word) (W : ℕ),
    f 0=x → (∀ j<r.length,(execute p (f j) []).val=f (j+1)) →
    (∀ j≤r.length,(f j).length≤W) →
    let R:=routine p
    ∃ steps last,steps≤C*(x.length+r.length+W+2)^d ∧
      Runs R.control steps (start (compile R.control 0) x r) last ∧
      R.control (key last)=none ∧ last.outRev.reverse=f r.length := by
  let prep:=Driver.loading 13
  let time:=Iterate.runtime p .var
  let pol:=budget (size p) 15 prep time
  obtain ⟨C,d,cap⟩:=pol.power
  refine ⟨C,d,?_⟩
  intro x r f W init next small
  let B:=x.length+r.length+W+1
  obtain ⟨n,z,hn,path,halt,out⟩:=path_of_trace p W f r 0
    (by simpa using next) (by simpa using small)
  rw [init] at path
  have startR : reg p (gate p 0) (clean x) [] r []=first (size p) 13 x r := by
    apply congrArg (fun w=>(⟨0,w,[]⟩ : Frame (size p) 15));funext i;fin_cases i <;> rfl
  rw [startR] at path
  obtain ⟨t,ht,boot⟩:=Driver.start_ok (size p) 13 x r
  obtain ⟨u,hu,run⟩:=program_ok (code p) path halt
  have m : x.length+r.length≤B := by dsimp [B];omega
  have wle : W≤B := by dsimp [B];omega
  have rle : r.length≤B := by dsimp [B];omega
  have perLe : per p W≤per p B := by
    unfold per
    gcongr
    exact (SimulatorPipeline.runtime p).monotone wle
  have hrun : n≤time.atN B := by
    change n≤B*per p B+(B+1)
    exact hn.trans (Nat.add_le_add (Nat.mul_le_mul rle perLe) (by omega))
  have hprep : t+regBits (first (size p) 13 x r)≤prep.atN B := ht.trans (prep.monotone m)
  have room : regBits (first (size p) 13 x r)+n+1≤prep.atN B+time.atN B+1 := by omega
  have workU:=(hu.trans (quadratic _ _ n _)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room 2))
  have fits : t+(u+1)≤pol.atN B := by
    simp only [pol,budget,P.atN,powP_at];omega
  let startConfig:=start (compile (routine p).control 0) x r
  have loaded : tapeMatch startConfig ⟨x,r,[],[]⟩ := ⟨load_rep _,load_rep _,load_rep _,rfl⟩
  obtain ⟨state,h,final,shape⟩:=(boot.seq run) startConfig rfl loaded
  exact ⟨_,state,fits.trans (cap B),h,final,
    (congrArg List.reverse shape.2.2.2).trans (by change z.outRev.reverse=_; simpa using out)⟩

end MostLikelyDelaunay.DeterministicIteration

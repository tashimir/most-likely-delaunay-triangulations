-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.TMLink
import MostLikelyDelaunay.Stacks

namespace MostLikelyDelaunay.TMCall
open WordMachine StackTape TMTable TMLink

structure Data where
  x : Word
  r : Word
  w : Word
  outRev : Word

structure Routine where
  s : ℕ
  control : Control s

def tapeMatch {s} (c : Config s) (v : Data) :=
  Represents c.x v.x ∧ Represents c.r v.r ∧ Represents c.w v.w ∧ c.outRev=v.outRev

def Contract (p : Routine) (n : ℕ) (input output : Data) :=
  ∀ c : Config p.s,c.state=0 → tapeMatch c input → ∃ z,
    Runs p.control n c z ∧ p.control (key z)=none ∧ tapeMatch z output

def seq (p q : Routine) : Routine := ⟨states p.s q.s,link p.control q.control⟩

theorem Contract.seq {p q : Routine} {n m v u w} (a : Contract p n v u)
    (b : Contract q m u w) : Contract (seq p q) (n+(m+1)) v w := by
  intro c zero matched
  let c₁:Config p.s:=⟨0,c.x,c.r,c.w,c.outRev⟩
  have same : embed (left p.s q.s) c₁=c := by
    obtain ⟨st,x,r,work,rev⟩:=c
    change st=0 at zero
    subst st;rfl
  obtain ⟨c₂,ha,haltA,vu⟩:=a c₁ rfl matched
  obtain ⟨c₃,hb,haltB,vw⟩:=b (restart c₂) rfl vu
  exact ⟨embed (right p.s q.s) c₃,same ▸ sequence _ _ ha haltA hb,sequence_done _ _ haltB,vw⟩

def fromStacks {s} (g : Stacks.Code s) : Routine := ⟨_,Stacks.control g⟩
def frame {s} (q : State s) (v : Data) : Stacks.Frame s := ⟨q,v.x,v.r,v.w,v.outRev⟩

theorem of_steps {s} (g : Stacks.Code s) {n i} (x y : Data)
    (steps : Stacks.Steps g n (frame 0 x) (frame i y))
    (stop : g (Stacks.frameKey (frame i y))=none) : Contract (fromStacks g) (2*n) x y := by
  intro c zero rep
  have enc : Stacks.Encodes c (frame (0 : State s) x) := ⟨zero,rep⟩
  obtain ⟨z,run,fin⟩:=Stacks.simulate_steps g steps enc
  exact ⟨z,run,Stacks.halt g fin stop,fin.2⟩

def skip : Routine := ⟨0,fun _=>none⟩

theorem skip_ok (v : Data) : Contract skip 0 v v :=
  fun c _ hv=>⟨c,.done c,rfl,hv⟩

theorem output {p : Routine} (C d : ℕ) {x r : Word} {v n}
    (h : Contract p n ⟨x,r,[],[]⟩ v) (bound : n≤C*(x.length+r.length+1)^d) :
    (execute (compile p.control (C+d)) x r).val=v.outRev.reverse := by
  obtain ⟨z,path,finish,record⟩:=h (start (compile p.control (C+d)) x r) rfl ⟨load_rep _,load_rep _,load_rep _,rfl⟩
  exact (execute_bounded p.control C d x r path finish bound).trans (congrArg List.reverse record.2.2.2)

end MostLikelyDelaunay.TMCall

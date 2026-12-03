-- Supports "Additive approximation for Gaussian sites by sampling or grid enumeration" in the paper.
import MostLikelyDelaunay.Fallback

namespace MostLikelyDelaunay.FaceCode
open Reduction

abbrev Triple := ℕ×ℕ×ℕ
def triples (n : ℕ) : List Triple :=
  (List.range n).flatMap (fun a=>((List.range n).flatMap (fun b=>(List.range n).map (fun c=>(b,c)))).map (fun bc=>(a,bc)))

theorem mem_triples (n : ℕ) (t : Triple) : t∈triples n ↔ t.1<n ∧ t.2.1<n ∧ t.2.2<n := by
  obtain ⟨a,b,c⟩:=t
  simp [triples,List.mem_flatMap,List.mem_map]

def face (n : ℕ) (t : Triple) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>i.val=t.1 ∨ i.val=t.2.1 ∨ i.val=t.2.2)

theorem labelled {n : ℕ} (a b c : Fin n) :
    face n (a.val,b.val,c.val)={a,b,c} := by
  ext i
  simp [face,Fin.ext_iff]

def selected (n : ℕ) (f : Faces n) (t : Triple) : Bool :=
  decide (t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ face n t∈f)

def code (n : ℕ) (f : Faces n) := (triples n).filter (selected n f)

private theorem increasing {n : ℕ} (s : Finset (Fin n)) (h : s.card=3) :
    ∃ a b c : Fin n,a<b ∧ b<c ∧ s={a,b,c} := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp h
  rcases lt_or_gt_of_ne ab with ab|ab <;> rcases lt_or_gt_of_ne ac with ac|ac <;>
    rcases lt_or_gt_of_ne bc with bc|bc
  all_goals first
    | exact ⟨a,b,c,ab,bc,rfl⟩
    | exact ⟨a,c,b,ac,bc,by ext i; simp only [Finset.mem_insert,Finset.mem_singleton];tauto⟩
    | exact ⟨b,a,c,ab,ac,by ext i; simp only [Finset.mem_insert,Finset.mem_singleton];tauto⟩
    | exact ⟨b,c,a,bc,ac,by ext i; simp only [Finset.mem_insert,Finset.mem_singleton];tauto⟩
    | exact ⟨c,a,b,ac,ab,by ext i; simp only [Finset.mem_insert,Finset.mem_singleton];tauto⟩
    | exact ⟨c,b,a,bc,ab,by ext i; simp only [Finset.mem_insert,Finset.mem_singleton];tauto⟩

theorem code_inj {n : ℕ} {f g : Faces n} (hf : Fallback.Valid f)
    (hg : Fallback.Valid g) (same : code n f=code n g) : f=g := by
  classical
  have shape {h : Faces n} (ok : Fallback.Valid h) {s} (mem : s∈h) : s.card=3 := by
    obtain ⟨p,_,_,rfl⟩:=ok
    exact (Finset.mem_filter.mp mem).2.1
  have forward (h h' : Faces n) (ok : Fallback.Valid h) (eqn : code n h=code n h') :
      ∀ s∈h,s∈h' := by
    intro s mem
    obtain ⟨a,b,c,ab,bc,rfl⟩:=increasing s (shape ok mem)
    let t : Triple:=(a.val,b.val,c.val)
    have membership (z : Faces n) : t∈code n z ↔ ({a,b,c}:Finset (Fin n))∈z := by
      simp [t,code,List.mem_filter,mem_triples,selected,labelled,a.isLt,b.isLt,c.isLt,
        show a.val<b.val from ab,show b.val<c.val from bc]
    exact (membership h').1 (eqn ▸ (membership h).2 mem)
  exact Finset.Subset.antisymm (forward _ _ hf same) (forward _ _ hg same.symm)

end MostLikelyDelaunay.FaceCode

-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridDiskSideSector
import MostLikelyDelaunay.GridDiskPeelComplete

namespace MostLikelyDelaunay.GridDiskPeel
open GridDiskStars GridDiskMeshGraph GridDiskNonalternating GridDiskCyclicIndex

variable {V : Type} [DecidableEq V]

theorem actual_ends (M : Mesh V) (u v : Vertex M) (e : Edge M) (pair : e.val={u.val,v.val}) :
    Ends (data M) e u v := by
  obtain ⟨ne,p⟩ := endpoints_spec M e
  have uv : u.val≠v.val := by
    intro eq; have sz := M.edgeSize e.val e.property; simp [pair,eq] at sz
  have eq := pair.symm.trans p
  have l := Finset.ext_iff.mp eq u.val
  have r := Finset.ext_iff.mp eq v.val
  unfold Ends
  change endpoints M e=(u,v) ∨ endpoints M e=(v,u)
  simp only [Prod.ext_iff,Subtype.ext_iff,Finset.mem_insert,Finset.mem_singleton] at *
  grind

theorem disk_noncrossing (a b : V) (R : V→List V) : Noncrossing a b R := by
  intro active outer M D B vs eq size
  let idx (j : ℕ) : Fin (B+1) := ⟨min j B,by omega⟩
  have idx_eq (i : Fin (B+1)) : idx i.val=i := by apply Fin.ext; exact Nat.min_eq_left (by omega)
  let vertex (i : Fin (B+1)) : Vertex M := ⟨vs i,(D.vertices _).1 (D.included _ (eq ▸ List.mem_ofFn.mpr ⟨i,rfl⟩))⟩
  let v (j : ℕ) := vertex (idx j)
  let next (i : Fin (B+1)) : Fin (B+1) := ⟨succIndex B i.val,by unfold succIndex; split <;> omega⟩
  let edge (j : ℕ) : Edge M := ⟨{vs (idx j),vs (next (idx j))},D.contourEdges _ _ (eq ▸ named_step vs (idx j))⟩
  have inj : Function.Injective vs := List.nodup_ofFn.mp (eq ▸ D.contourSimple)
  have index (i : ℕ) (h : i≤B) : (idx i).val=i := Nat.min_eq_left h
  have following (i : ℕ) (h : i≤B) : idx (succIndex B i)=next (idx i) := by
    apply Fin.ext
    simp only [next,index i h]
    change min (succIndex B i) B=succIndex B i
    exact Nat.min_eq_left (by unfold succIndex; split <;> omega)
  have ends (i : ℕ) (h : i≤B) : Ends (data M) (edge i) (v i) (v (succIndex B i)) := by
    apply actual_ends; change {vs (idx i),vs (next (idx i))}={vs (idx i),vs (idx (succIndex B i))}
    rw [following i h]
  have nonalt := no_cross (data M) (physicalSides M) none (fill_disk D vs eq.symm size)
    B v edge (fun i hi j hj e => by
      have same := congrArg Fin.val (inj (congrArg Subtype.val e))
      simpa only [index i hi,index j hj] using same) ends
  have sector (i : ℕ) (pos : 0 < i) (h : i≤B) : SectorAt (data M) (physicalSides M) none v edge i := by
    let k := idx i
    let p : Fin (B+1) := ⟨prevIndex B k.val,by unfold prevIndex; split <;> omega⟩
    have prior : idx (i-1)=p := by apply Fin.ext; simp only [p,k,index i h,index (i-1) (by omega),prevIndex]; simp [Nat.ne_of_gt pos]
    have leads : next (idx (i-1))=k := by
      apply Fin.ext; simp only [next,k,succIndex,index i h,index (i-1) (by omega)]; split <;> omega
    apply side_sector D (v i) (vs p) (vs (next k)) (edge (i-1)) (edge i)
    · change {vs (idx (i-1)),vs (next (idx (i-1)))}={vs k,vs p}
      rw [leads,prior,Finset.pair_comm]
    · rfl
    · exact charts D vs eq.symm size k
  intro i j k m ij jk km ik jm
  have witness (x y : Fin (B+1)) (adj : vs y∈filtered R active (vs x)) :
      ∃ e,Ends (data M) e (v x) (v y) := by
    let e : Edge M := ⟨{vs x,vs y},(D.edges _ _).1 adj⟩
    refine ⟨e,actual_ends M _ _ _ ?_⟩
    simp only [e,v,idx_eq,vertex]
  exact nonalt sector i j k m ij jk km (witness _ _ ik) (witness _ _ jm)

theorem Disk.peels {a b : V} {R active outer} {M : Mesh V} (D : Disk a b R active outer M) :
    ∃ out : GridContourPeeling.Certified a b outer, GridContourPeeling.peel a b R active.length active outer=some out ∧
      out.seen.Perm active ∧ Represents out.edges (graph M.edges) :=
  D.peel_at_length (disk_noncrossing a b R)
end MostLikelyDelaunay.GridDiskPeel

-- Supports "Introduction" in the paper.
import MostLikelyDelaunay.InputGraph
import MostLikelyDelaunay.ReadDecoder

namespace MostLikelyDelaunay.Original
open GridEdgeListProducer GridSparseLabels

abbrev Vertex (raw : List Arc) := Fin (names raw).length
def label (raw : List Arc) : Vertex raw ↪ ℕ where
  toFun := (names raw).get
  inj' _ _ := (compact raw).1.get_inj_iff.mp

def named (raw : List Arc) (S : Finset (Vertex raw)) := S.map (label raw)

def independent (raw : List Arc) (T : Finset ℕ) : Prop :=
  (∀ v∈T,v∈names raw) ∧ ∀ e∈raw, ¬(e.1∈T ∧ e.2∈T)

def maximum (raw : List Arc) (T : Finset ℕ) : Prop :=
  independent raw T ∧ ∀ U, independent raw U → U.card≤T.card

def indices (raw : List Arc) (T : Finset ℕ) : Finset (Vertex raw) :=
  Finset.univ.filter (fun i => label raw i∈T)

theorem restore (raw : List Arc) {T : Finset ℕ} (h : ∀ v∈T,v∈names raw) :
    named raw (indices raw T)=T := by
  ext v
  simp only [named,Finset.mem_map,indices,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact hi
  · intro hv
    have read : label raw (index raw v (h _ hv))=v := reads ..
    exact ⟨_,read.symm ▸ hv,read⟩

theorem same_edges (raw : List Arc) (simple : (raw++raw.map Prod.swap).Nodup)
    (u v : Vertex raw) : (GridForest.graph (encoded raw)).Adj u v ↔
      (label raw u,label raw v)∈raw ∨ (label raw v,label raw u)∈raw := by
  have forward (a b : Vertex raw) : (a,b)∈encoded raw ↔ (label raw a,label raw b)∈raw := by
    apply Iff.trans _ (congrArg (fun xs => (label raw a,label raw b)∈xs) (restores raw)).to_iff
    constructor
    · exact fun h => List.mem_map.mpr ⟨(a,b),h,rfl⟩
    · intro h
      obtain ⟨⟨x,y⟩,hit,eq⟩:=List.mem_map.mp h
      have e : label raw x=label raw a := congrArg Prod.fst eq
      have f : label raw y=label raw b := congrArg Prod.snd eq
      rwa [(label raw).injective e,(label raw).injective f] at hit
  rw [GridForest.adj_mem,←forward,←forward]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  have mem := h.elim id id
  obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp mem
  exact (GridDiskPacked.simple_edges (encoded raw) (input_simple raw simple)).1 ⟨i,hi⟩
    (by change ((encoded raw)[i]).1=((encoded raw)[i]).2; rw [read])

theorem maximum_names {raw : List Arc} (simple : (raw++raw.map Prod.swap).Nodup)
    {S : Finset (Vertex raw)} (h : Score.MaximumIndependent (GridForest.graph (encoded raw)) S) :
    maximum raw (named raw S) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact (names raw).get_mem i
  · rintro ⟨a,b⟩ mem ⟨ha,hb⟩
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hb
    exact h.1 i hi j hj ((same_edges raw simple i j).2 (.inl mem))
  · intro T ht
    have indep : Score.Independent (GridForest.graph (encoded raw)) (indices raw T) := by
      intro i hi j hj adj
      have a := (Finset.mem_filter.mp hi).2
      have b := (Finset.mem_filter.mp hj).2
      rcases (same_edges raw simple i j).1 adj with hit|hit
      · exact ht.2 _ hit ⟨a,b⟩
      · exact ht.2 _ hit ⟨b,a⟩
    calc T.card = (named raw (indices raw T)).card := congrArg Finset.card (restore raw ht.1).symm
         _ = _ := Finset.card_map ..
         _ ≤ S.card := h.2 _ indep
         _ = _ := (Finset.card_map ..).symm

end MostLikelyDelaunay.Original

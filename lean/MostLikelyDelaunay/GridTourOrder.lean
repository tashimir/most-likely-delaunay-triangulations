-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.PlaneEmbeddingTour

namespace MostLikelyDelaunay.GridTourOrder

open GridEdgeListProducer

private theorem initialSegment {D : Type} (p : D → D) (g : D → Arc) (inj : Function.Injective g)
    (f : Arc → Arc) (step : ∀ u,f (g u)=g (p u)) (a : D)
    {k fuel : ℕ} {b : D} (enough : k+1≤fuel) (last : (p^[k+1]) b=a)
    (early : ∀ i,0 < i → i≤k → (p^[i]) b≠a) :
    tour f (g a) fuel (g b)=List.ofFn (fun i : Fin (k+1) => g ((p^[i.val]) b)) := by
  induction k generalizing b fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have eq : p b=a := last
      simp [tour,step,eq]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ne : g (p b)≠g a := fun eq => early 1 (by omega) (by omega) (inj eq)
      have endAt : (p^[k+1]) (p b)=a := last
      have skip (i : ℕ) (pos : 0 < i) (bound : i≤k) : (p^[i]) (p b)≠a := early (i+1) (by omega) (by omega)
      rw [tour,step,ite_eq_right ne,ih (by omega) endAt skip]
      symm
      rw [List.ofFn_succ]
      rfl

theorem exact_order {D : Type} [Fintype D] (p : Equiv.Perm D) (g : D → Arc) (inj : Function.Injective g)
    (f : Arc → Arc) (step : ∀ u,f (g u)=g (p u)) (a : D) (fuel : ℕ) (enough : Fintype.card D≤fuel) :
    tour f (g a) fuel (g a)=List.ofFn (fun i : Fin (Function.minimalPeriod (p : D→D) a) =>
      g (((p : D→D)^[i.val]) a)) := by
  classical
  have rel : Function.IsPeriodicPt (p : D→D) (orderOf p) a := by
    change ((p : D→D)^[orderOf p]) a=a
    rw [p.iterate_eq_pow,pow_orderOf_eq_one]
    rfl
  let h := Function.minimalPeriod (p : D→D) a
  have pos : 0<h := Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos p) rel
  have recur : ((p : D→D)^[h]) a=a := Function.iterate_minimalPeriod
  have size : h≤fuel := Function.minimalPeriod_le_card.trans enough
  obtain ⟨k,eq⟩ : ∃ k,h=k+1 := ⟨h-1,by omega⟩
  exact (initialSegment _ _ inj f step a (k:=k) (by omega) (by rwa [←eq]) (fun i hi lt =>
    Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (show i<h by omega))).trans (by
      change List.ofFn (fun i : Fin (k+1) => g (((p : D → D)^[i.val]) a))=
        List.ofFn (fun i : Fin h => g (((p : D → D)^[i.val]) a))
      rw [eq])

theorem no_repeats {D : Type} [Fintype D] (p : Equiv.Perm D) (g : D → Arc) (inj : Function.Injective g)
    (f : Arc → Arc) (step : ∀ u,f (g u)=g (p u)) (a : D) (fuel : ℕ) (enough : Fintype.card D≤fuel) :
    (tour f (g a) fuel (g a)).Nodup := by
  rw [exact_order p g inj f step a fuel enough,List.nodup_ofFn]
  intro i j eq
  exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (inj eq))

end MostLikelyDelaunay.GridTourOrder

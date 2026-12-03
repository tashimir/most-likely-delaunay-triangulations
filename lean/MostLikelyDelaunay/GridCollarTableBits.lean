-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarScanBits
import MostLikelyDelaunay.GridRecoveredLabels

namespace MostLikelyDelaunay.GridCollarTableBits

open GridEdgeListProducer BitArithmeticWords GridRecoveredFaceIndex GridRecoveredLabels GridCollarScanBits

def distinctRun (w : ℕ) : List ℕ → Meter (List ℕ)
  | [] => ⟨[],slot w⟩
  | a::xs =>
    let t:=distinctRun w xs
    ⟨if a∈t.val then t.val else a::t.val,t.cost+(t.val.length+2)*slot w⟩

theorem distinct_spec (w : ℕ) (xs : List ℕ) :
    (distinctRun w xs).val=xs.dedup ∧ (distinctRun w xs).cost≤(xs.length+1)^2*slot w := by
  induction xs with
  | nil => simp [distinctRun]
  | cons a xs ih =>
    have sz := (List.dedup_sublist xs).length_le
    refine ⟨by simp only [distinctRun,ih.1,List.dedup_cons'],?_⟩
    change (distinctRun w xs).cost+((distinctRun w xs).val.length+2)*slot w ≤ (xs.length+1+1)^2*slot w
    rw [ih.1]
    calc _ ≤ (xs.length+1)^2*slot w+(xs.length+2)*slot w := Nat.add_le_add ih.2 (Nat.mul_le_mul_right _ (by omega))
         _ ≤ _ := by nlinarith [Nat.zero_le (xs.length*slot w)]

def faceRun (w : ℕ) (rs : Rotation) (ds : List Arc) (d : Arc) : Meter ℕ :=
  let t:=traceRun w false rs d ds.length d
  let a:=mapRun w (fun e => indexRun w e ds) t.val
  ⟨a.val.min?.getD ds.length,t.cost+a.cost+(a.val.length+2)*slot w⟩

def faceCap (w s : ℕ) := (s+1)*((6*s+10)*slot w)+(s+1)*((s+1)*slot w+slot w)+(s+2)*slot w

theorem face_spec (w s : ℕ) (rs : Rotation) (safe : fits rs s) (arcs : (arcRows rs).length≤s) (d : Arc) :
    (faceRun w rs (arcRows rs) d).val=faceIndex rs d ∧ (faceRun w rs (arcRows rs) d).cost≤faceCap w s := by
  let ds := arcRows rs
  have dlen : ds.length≤s := arcs
  let tr := traceRun w false rs d ds.length d
  let ids := mapRun w (fun e => indexRun w e ds) tr.val
  have src:=trace_spec w s false rs safe d ds.length d
  have size : tr.val.length≤s := src.2.1.trans arcs
  have ti : tr.cost≤(s+1)*((6*s+10)*slot w) := src.2.2.trans (Nat.mul_le_mul_right _ (by omega))
  have mapSpec:=map_spec w (fun e => indexRun w e ds) tr.val ((s+1)*slot w)
    (fun e _ => (index_spec w e ds).2.trans (Nat.mul_le_mul_right _ (by omega)))
  have out : ids.val=tr.val.map (fun e => ds.idxOf e) := by simpa only [(index_spec w _ ds).1] using mapSpec.1
  refine ⟨?_,?_⟩
  · change ids.val.min?.getD ds.length=_
    rw [out]
    exact congrArg (fun l : List Arc => (l.map (fun e => ds.idxOf e)).min?.getD ds.length) src.1
  · change tr.cost+ids.cost+(ids.val.length+2)*slot w≤_
    have len : ids.val.length≤s := by rw [out,List.length_map]; exact size
    exact Nat.add_le_add (Nat.add_le_add ti (mapSpec.2.trans (Nat.mul_le_mul_right _ (by omega))))
      (Nat.mul_le_mul_right _ (by omega))

def cornerRun (n w : ℕ) (ds : List Arc) (p : Arc) : Meter ℕ :=
  let r:=indexRun w p ds
  ⟨n+r.val,r.cost+slot w⟩

def init (n w : ℕ) (rs : Rotation) (seed : Arc) : Meter (List ℕ × ℕ) :=
  let ds:=arcRows rs
  let cs:=mapRun w (cornerRun n w ds) ds
  let ks:=mapRun w (faceRun w rs ds) ds
  let fs:=distinctRun w ks.val
  let base:=rs.map Prod.fst
  let centres:=fs.val.map (fun i => n+ds.length+i)
  let tip:=cornerRun n w ds seed
  ⟨(base++cs.val++centres,tip.val),
    cs.cost+ks.cost+fs.cost+tip.cost+(10*(rs.length+ds.length+fs.val.length)+12)*slot w⟩

def initCap (w s : ℕ) :=
  (s+1)*(((s+1)*slot w+slot w)+slot w)+(s+1)*(faceCap w s+slot w)+
  (s+1)^2*slot w+((s+1)*slot w+slot w)+(30*s+12)*slot w

theorem init_spec (n w s : ℕ) (rs : Rotation) (seed : Arc) (safe : fits rs s) (arcs : (arcRows rs).length≤s) :
    (init n w rs seed).val=((collar n rs seed).1,(collar n rs seed).2.2) ∧
    (init n w rs seed).cost ≤ initCap w s := by
  let ds := arcRows rs
  have dlen : ds.length≤s := arcs
  have cspec (a : Arc) : (cornerRun n w ds a).val=n+ds.idxOf a ∧ (cornerRun n w ds a).cost≤(s+1)*slot w+slot w :=
    ⟨congrArg (n+·) (index_spec w a ds).1,Nat.add_le_add_right ((index_spec w a ds).2.trans
      (Nat.mul_le_mul_right _ (by omega))) _⟩
  let cs:=mapRun w (cornerRun n w ds) ds
  let ks:=mapRun w (faceRun w rs ds) ds
  let fs:=distinctRun w ks.val
  have c:=map_spec w (cornerRun n w ds) ds ((s+1)*slot w+slot w) (fun a _ => (cspec a).2)
  have k:=map_spec w (faceRun w rs ds) ds (faceCap w s) (fun a _ => (face_spec w s rs safe arcs a).2)
  have cv : cs.val=ds.map (fun a => n+ds.idxOf a) := by simpa only [(cspec _).1] using c.1
  have kv : ks.val=ds.map (faceIndex rs) := k.1.trans (List.map_congr_left (fun a _ => (face_spec w s rs safe arcs a).1))
  have f:=distinct_spec w ks.val
  have fv : fs.val=(ds.map (faceIndex rs)).dedup := f.1.trans (congrArg List.dedup kv)
  have ksize : ks.val.length≤s := by rw [kv,List.length_map];exact arcs
  have fsize : fs.val.length≤s := by rw [fv];exact ((List.dedup_sublist _).length_le.trans (by simpa using arcs))
  refine ⟨?_,?_⟩
  · change (rs.map Prod.fst++cs.val++fs.val.map _,(cornerRun n w ds seed).val)=_
    rw [cv,fv,(cspec seed).1];rfl
  · change cs.cost+ks.cost+fs.cost+(cornerRun n w ds seed).cost+_ ≤ _
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · apply Nat.add_le_add
        · exact Nat.add_le_add (c.2.trans (Nat.mul_le_mul_right _ (by omega))) (k.2.trans (Nat.mul_le_mul_right _ (by omega)))
        · exact f.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      · exact (cspec seed).2
    · exact Nat.mul_le_mul_right _ (by have := safe.1;change 10*(rs.length+ds.length+fs.val.length)+12≤_;omega)

end MostLikelyDelaunay.GridCollarTableBits

-- Supports "Coordinates for the cycles and bridges" in the paper.
import MostLikelyDelaunay.GridCollarTableBits
import MostLikelyDelaunay.GridCollarReads

namespace MostLikelyDelaunay.GridCollarRowBits

open GridEdgeListProducer BitArithmeticWords GridRecoveredFaceIndex GridCollarScanBits GridCollarTableBits

def cornerCap (w s : ℕ) := (s+1)*slot w+slot w
def stepCap (w s : ℕ) := (6*s+9)*slot w

def oldGroup (n w : ℕ) (rs : Rotation) (ds : List Arc) (u a : ℕ) : Meter (List ℕ) :=
  let a₀:=cornerRun n w ds (a,u)
  let step:=stepRun false w rs (a,u)
  let a₁:=cornerRun n w ds step.val
  ⟨[a,a₀.val,a₁.val],a₀.cost+step.cost+a₁.cost+3*slot w⟩

def groupCap (w s : ℕ) := cornerCap w s+stepCap w s+cornerCap w s+3*slot w

def readRow (n w : ℕ) (rs : Rotation) (ds : List Arc) (seed : Arc) (u : ℕ) : Meter (List ℕ) :=
  if u<n then
    let t:=neighbours w u rs
    let rows:=mapRun w (oldGroup n w rs ds u) t.val
    ⟨rows.val.flatten,t.cost+rows.cost+(4*t.val.length+4)*slot w⟩
  else if u<n+ds.length then
    let p:=ds[u-n]?.getD seed
    let back:=stepRun true w rs p
    let fore:=stepRun false w rs p
    let f:=faceRun w rs ds p
    let a:=cornerRun n w ds back.val
    let b:=cornerRun n w ds fore.val
    ⟨[p.1,a.val,n+ds.length+f.val,b.val,p.2],back.cost+fore.cost+f.cost+a.cost+b.cost+(ds.length+12)*slot w⟩
  else
    let p:=ds[u-(n+ds.length)]?.getD seed
    let path:=traceRun w true rs p ds.length p
    let ns:=mapRun w (cornerRun n w ds) path.val
    ⟨ns.val,path.cost+ns.cost+(ds.length+8)*slot w⟩

def rowCap (w s : ℕ) :=
  (s+1)*slot w+(s+1)*(groupCap w s+slot w)+(4*s+4)*slot w+
  (2*stepCap w s+faceCap w s+2*cornerCap w s+(s+12)*slot w)+
  ((s+1)*((6*s+10)*slot w)+(s+1)*(cornerCap w s+slot w)+(s+8)*slot w)

theorem read_spec (n w s : ℕ) (rs : Rotation) (seed : Arc) (u : ℕ) (safe : fits rs s) (arcs : (arcRows rs).length≤s) :
    (readRow n w rs (arcRows rs) seed u).val=(collar n rs seed).2.1 u ∧
    (readRow n w rs (arcRows rs) seed u).cost≤rowCap w s := by
  let ds := arcRows rs
  have dlen : ds.length≤s := arcs
  have c (e : Arc) : (cornerRun n w ds e).val=n+ds.idxOf e ∧ (cornerRun n w ds e).cost≤cornerCap w s :=
    ⟨congrArg (n+·) (index_spec w e ds).1,Nat.add_le_add_right ((index_spec w e ds).2.trans (Nat.mul_le_mul_right _ (by omega))) _⟩
  have f (e : Arc) : (faceRun w rs ds e).val=faceIndex rs e ∧ (faceRun w rs ds e).cost≤faceCap w s :=
    face_spec w s rs safe arcs e
  change (readRow n w rs ds seed u).val=(collar n rs seed).2.1 u ∧ (readRow n w rs ds seed u).cost≤rowCap w s
  have h (b : Bool) (e : Arc) := step_spec b w s rs safe e
  by_cases old : u<n
  · let t:=neighbours w u rs
    let rows:=mapRun w (oldGroup n w rs ds u) t.val
    have g (a : ℕ) : (oldGroup n w rs ds u a).val=[a,n+ds.idxOf (a,u),n+ds.idxOf (next rs (a,u))] ∧
        (oldGroup n w rs ds u a).cost≤groupCap w s := by
      refine ⟨by simp only [oldGroup,(c _).1,(h _ _).1];rfl,?_⟩
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (c _).2 (h _ _).2) (c _).2) _
    have mr:=map_spec w (oldGroup n w rs ds u) t.val (groupCap w s) (fun a _ => (g a).2)
    have ts : t.val.length≤s := by
      rw [show t.val=(rs.lookup u).getD [] from (neighbours_spec w u rs).1]
      cases eq : rs.lookup u with
      | none => simp
      | some l =>
        obtain ⟨pre,post,eq,_⟩:=List.lookup_eq_some_iff.mp eq
        exact safe.2 (u,l) (by rw [eq];simp)
    refine ⟨?_,?_⟩
    · rw [show (readRow n w rs ds seed u).val=rows.val.flatten by simp [readRow,old,rows,t]]
      change ((mapRun w (oldGroup n w rs ds u) t.val).val).flatten=_
      rw [mr.1]
      simp only [(g _).1,show t.val=(rs.lookup u).getD [] from (neighbours_spec w u rs).1]
      change _=GridCollarReads.row n rs seed u
      rw [GridCollarReads.old_row rs seed old]
      rfl
    · simp only [readRow,ite_eq_left old]
      have x := (neighbours_spec w u rs).2.trans (Nat.mul_le_mul_right (slot w) (show rs.length+1≤s+1 by have := safe.1;omega))
      have y := mr.2.trans (Nat.mul_le_mul_right _ (show t.val.length+1≤s+1 by omega))
      have z := Nat.mul_le_mul_right (slot w) (show 4*t.val.length+4≤4*s+4 by omega)
      change t.cost+rows.cost+(4*t.val.length+4)*slot w≤_
      exact (Nat.add_le_add (Nat.add_le_add x y) z).trans (by unfold rowCap;omega)
  · by_cases mid : u<n+ds.length
    · let p:=ds[u-n]?.getD seed
      simp only [readRow,ite_eq_right old,ite_eq_left mid]
      constructor
      · change _=GridCollarReads.row n rs seed u
        simp only [(c _).1,(h _ _).1,(f _).1]
        change _=(if u<n then _ else if u<n+ds.length then _ else _)
        rw [ite_eq_right old,ite_eq_left mid];rfl
      · have x := Nat.add_le_add (h true p).2 (h false p).2
        have z := Nat.mul_le_mul_right (slot w) (show ds.length+12≤s+12 by omega)
        apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add x (f p).2) (c _).2) (c _).2) z).trans
        unfold rowCap stepCap
        omega
    · let p:=ds[u-(n+ds.length)]?.getD seed
      let tr:=traceRun w true rs p ds.length p
      have src:=trace_spec w s true rs safe p ds.length p
      have len : tr.val.length≤s:=src.2.1.trans dlen
      have maps:=map_spec w (cornerRun n w ds) tr.val (cornerCap w s) (fun a _ => (c a).2)
      simp only [readRow,ite_eq_right old,ite_eq_right mid]
      constructor
      · change (mapRun w (cornerRun n w ds) tr.val).val=_
        rw [maps.1]
        simp only [(c _).1,show tr.val=tour (hop true rs) p ds.length p from src.1]
        change _=(if u<n then _ else if u<n+ds.length then _ else _)
        rw [ite_eq_right old,ite_eq_right mid];rfl
      · have x:=src.2.2.trans (Nat.mul_le_mul_right _ (show ds.length+1≤s+1 by omega))
        have y:=maps.2.trans (Nat.mul_le_mul_right _ (show tr.val.length+1≤s+1 by omega))
        have z:=Nat.mul_le_mul_right (slot w) (show ds.length+8≤s+8 by omega)
        exact (Nat.add_le_add (Nat.add_le_add x y) z).trans (by unfold rowCap;omega)

end MostLikelyDelaunay.GridCollarRowBits

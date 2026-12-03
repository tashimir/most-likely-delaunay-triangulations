-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.ImplementationBoundary
import MostLikelyDelaunay.KeepLeft
import MostLikelyDelaunay.SeedProgram
import MostLikelyDelaunay.QueryWriter

namespace MostLikelyDelaunay.OracleAssembly
open MachineModel WordMachine GraphWrapper ClassesEncoding

def packet (i : GraphCode) (w : Word) :=
  (RepeatedConstruction.prepare i.constants i.degree (decode w).val.1).val

def checked (i : GraphCode) (w reply : Word) : Bool :=
  (OneCallDecision.decideReply (decode w).val.1 (decode w).val.2 (packet i w).2
      (FaceWire.decode reply).val).val

def coordinateRoutine (p : Machine) :=
  Compose.machine p (TMTable.compile QueryWriter.serializer.control 44)

def wrapper (i : GraphCode) (prepare check : Machine) := KeepLeft.machine
  (Compose.machine (coordinateRoutine prepare)
    (SeedProgram.machine i.algorithm.machine i.algorithm.randClock)) check

theorem wrapper_exact (i : GraphCode) (prepare check : Machine) (w r : Word)
    (geometry : (execute prepare w []).val=QueryWriter.coordList (packet i w).1)
    (verifies : ∀ reply,(execute check w reply).val.headD false=checked i w reply) :
    (execute (wrapper i prepare check) w r).val.headD false=rawAnswer i w r := by
  unfold wrapper coordinateRoutine
  rw [KeepLeft.exact_result,Compose.exact_result,Compose.exact_result,geometry,
    QueryWriter.native_query,QueryWire.write_val,SeedProgram.run_solver,verifies]
  rfl

def GeometryCode (F : SingleSchedule.Constants) (degree : ℕ) (prepare : Machine) : Prop :=
  ∀ w,Legal w → (execute prepare w []).val=
    QueryWriter.coordList (RepeatedConstruction.prepare F degree (decode w).val.1).val.1

def ReplyCode (F : SingleSchedule.Constants) (degree : ℕ) (check : Machine) : Prop :=
  ∀ w,Legal w → ∀ reply,(execute check w reply).val.headD false=
    (OneCallDecision.decideReply (decode w).val.1 (decode w).val.2
      (RepeatedConstruction.prepare F degree (decode w).val.1).val.2 (FaceWire.decode reply).val).val

theorem compilation_of_geometry_and_reply
    (geometry : ∀ F d,∃ p,GeometryCode F d p)
    (checker : ∀ F d,∃ v,ReplyCode F d v) :
    ClassesNative.Compilation basis := by
  apply ImplementationBoundary.compilation_of_wrappers
  intro i
  obtain ⟨p,pre⟩:=geometry i.constants i.degree
  obtain ⟨v,verify⟩:=checker i.constants i.degree
  exact ⟨wrapper i p v,fun w r legal _=>wrapper_exact i p v w r (pre w legal) (verify w legal)⟩

end MostLikelyDelaunay.OracleAssembly

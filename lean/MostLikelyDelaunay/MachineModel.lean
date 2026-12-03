-- Supports "Hardness of relative Delaunay approximation in the plane and its randomized consequence" in the paper.
import MostLikelyDelaunay.WordKernel
import MostLikelyDelaunay.ClassesEncoding
import MostLikelyDelaunay.Coded
import MostLikelyDelaunay.Randomized
import MostLikelyDelaunay.VerifyWitness

namespace MostLikelyDelaunay.MachineModel
open Classes ClassesEncoding SingleSchedule

structure GraphCode where
  constants : Constants
  degree : ℕ
  algorithm : Coded.Algorithm

abbrev MapCode := {p : WordMachine.Machine // ∀ w,Legal ((WordKernel.wordMap p).run w).val}

def basis : Basis Input size where
  WordCode:=WordKernel.WordCode
  GraphCode:=GraphCode
  MapCode:=MapCode
  WordMapCode:=WordMachine.Machine
  word:=WordKernel.wordKernel
  graph:=fun i=>Runtime.kernel i.constants i.degree (Coded.solver i.algorithm) (Coded.fast i.algorithm)
  toGraph:=fun p=>toGraph (WordKernel.wordMap p.val) p.property
  toWord:=WordKernel.wordMap

end MostLikelyDelaunay.MachineModel

import CombUnipotent.Theory.JAMSOrbitTests
import CombUnipotent.Theory.JAMSCharacterIdeal
import CombUnipotent.Annihilator.FaithfulGenerator

/-! # The counit on adjoints, highest weight relations and actions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Continuation.AV

theorem zero_lie_factors {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (d : f.U n
    →ₐ[ℂ] Module.End ℂ V) (hz : ∀ x : f.Lie n, d (ι ℂ x) = 0) :
    d = (Algebra.ofId ℂ (Module.End ℂ V)).comp (matrixData f n).augmentation := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change d (ι ℂ x) = (Algebra.ofId ℂ (Module.End ℂ V)) ((matrixData f n).augmentation (ι ℂ x))
  have h : (matrixData f n).augmentation (ι ℂ x) = 0 := (matrixData f n).augment_gen x
  rw [hz x, h, map_zero]

end BMSZ.Theory.Paper.JAMS.Family

import CombUnipotent.Theory.JAMSCharacter
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The complex determinant cover in JAMS Table 2.1 -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The complexification of the covered unitary group in Table 2.1. -/
def detCover (n : ℕ) : Subgroup ((Mat n)ˣ × ℂˣ) :=
  ((MonoidHom.snd (Mat n)ˣ ℂˣ) ^ 2).eqLocus
    (GeneralLinearGroup.det.comp (MonoidHom.fst (Mat n)ˣ ℂˣ))

/-- Forget the square root, keeping the full invertible complex matrix. -/
def detProjection (n : ℕ) : detCover n →* (Mat n)ˣ :=
  (MonoidHom.fst _ _).comp (detCover n).subtype

end BMSZ.Theory.Paper.JAMS.Family

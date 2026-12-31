import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # Point equality transfers the two values to the normalized pencil identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.ClassicalSpace.PolarOrbit.Graded BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {Q : ClassicalSpace V} {C : ClassicalSpace W} {T : End ℂ V} {y : End ℂ W}
    {D : ILS}

/-- Point equality transfers the two values to the normalized pencil identity. -/
theorem pencil_limit_image {κ : Kind} {k : ℕ} {Y : SYD} {c : Signs} {D : ILS}
    (hy : Permitted κ k Y)
    (hg : k < rows Y → orthogonal κ = true ∧ rows Y = k+1)
    (ha : c ∈ choices κ k Y)
    (he : point D.unmark = point (term κ k Y c)) (n : ℕ) :
    value D.unmark (n+2) + (if n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false then value D.unmark 0 else (0,0)) = value Y n := by
  have h : ∀ i, value D.unmark i = value (term κ k Y c) i := point_eq.mp he
  rw [h (n + 2), h 0]
  exact pencil_limit_normalized hy hg ha n

end BMSZ.Theory.LeviExtension.Effective

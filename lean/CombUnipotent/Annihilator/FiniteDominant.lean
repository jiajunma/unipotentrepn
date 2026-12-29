import CombUnipotent.Annihilator.ReflectedWeight
import CombUnipotent.Annihilator.SimpleSupport
import CombUnipotent.Annihilator.VermaMonomials
import CombUnipotent.Annihilator.HighestBasis

/-! # Finite-dimensional simple quotients of dominant integral highest weight
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem dominant_finite {δ : B.Weight} {M : Fibre D.U}
    (hq : R.IsSimpleQuotient (δ + R.rho) M)
    (hi : δ ∈ R.weightGroup) (hd : R.DominantWeight δ) :
    FiniteDimensional ℂ M.V := by
  refine R.finite_of_weyl_weights hq ?_
  intro μ x hx hn w
  apply R.support_of_simple (fun η ↦ ∃ y ∈ B.spaceAt M η, y ≠ 0) _ w μ ⟨x, hx, hn⟩
  rintro a η ⟨y, hy, h⟩
  exact R.reflected_weight hq hi hd a hy h

/-- The normalized finite highest weight theorem, including the full centre. -/
theorem dominant_modules : R.DominantModules := by
  intro δ hi hd
  obtain ⟨M, hq⟩ := R.simple_exists (δ + R.rho)
  letI := R.dominant_finite hq hi hd
  exact ⟨M, hq, R.finite_basis_of_lowered R.lowered hq⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots

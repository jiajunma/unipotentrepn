import CombUnipotent.Howe.SignRows
import CombUnipotent.Howe.FiniteUnique

/-!
# One compact normalization for every occurrence of a row

Use the same inverse root as the family bound. Writing this auxiliary
vacuum by its exponent lets us apply transport to both adjacent pairs.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open BMSZ.AC Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Analysis.Symplectic PolynomialImage
open Cycle.Stabilizer Cycle.Stabilizer.FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit

def rowExponent (k : Kind) : ℤ := if k = .M then -1 else 0

abbrev rowCover (S : ClassicalGroup) :=
  SquareRoot.cover S.space S.sig.kind (rowExponent S.sig.kind)

variable (S : ClassicalGroup)

theorem row_cover : rowCover S = shared S := by
  have he : (rowCover S).vacuum = (shared S).vacuum := by
    ext x
    change SquareRoot.line S.space S.sig.kind x ^ rowExponent S.sig.kind =
      SquareRoot.root S.space S.sig.kind x⁻¹
    by_cases hk : S.sig.kind = .M
    · rw [rowExponent,ite_eq_left hk,SquareRoot.line,ite_eq_left hk,zpow_neg_one]
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul,mul_inv_cancel,map_one]
    rw [rowExponent,ite_eq_right hk,zpow_zero,SquareRoot.trivial S.space S.sig.kind hk]
    rfl
  exact congrArg (fun v ↦ { shared S with vacuum := v }) he

theorem row_classical : ClassicalCover (rowCover S) :=
  CompactVacuum.odd_cover S.space S.sig.kind _ (fun h ↦ by rw [rowExponent,ite_eq_left h]; decide)

theorem row_real (d : S.CoverData) :
    RealMatrix (rowCover S) (ClassicalLift.compactLift d.standard.line) := by
  rw [row_cover]
  exact Weak.real_shared d

/-- The vector space and the two actions of a row before any smooth comparison. -/
structure AlgebraicRow (S : ClassicalGroup) where
  V : Type
  [add : AddCommGroup V]
  [space : Module ℂ V]
  M : HC (rowCover S) V

attribute [instance] AlgebraicRow.add AlgebraicRow.space

end BMSZ.Howe.SmoothTower

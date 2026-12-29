import CombUnipotent.Annihilator.SpringerSpace
import CombUnipotent.Annihilator.TopPiece
import CombUnipotent.Annihilator.VermaEigen

/-! # Reading the orbit from the leading term of a cyclic character -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable {M : Fibre D.U} {v : M.V} {ν : B.Weight}

/-- This proof does not require a simple module or regular character. -/
theorem top_span_le [Sl : BMSZ.LocalAssumptions.OrbitalSlices R]
    (d : R.PositiveDirection) (l : R.Lowered) (h : R.Generates ν M v)
    (O : D.Orbit) (e : D.pbw.av M = O.variety) :
    R.topSpan (D.pbw.cyclic M v) ≤ R.gamma O := by
  have : BMSZ.LocalAssumptions.Lowering R := ⟨l⟩
  have : BMSZ.LocalAssumptions.NegativeHeight R := ⟨R.height_of_positive d⟩
  have : BMSZ.LocalAssumptions.CyclicEstimate D.pbw := ⟨D.pbw.cyclic_growth⟩
  apply Submodule.span_mono
  apply Set.image_mono
  rintro X ⟨hx,hc,hi,he⟩
  exact R.orbital_piece h O e X hx hc hi he

theorem first_orbital [Sl : BMSZ.LocalAssumptions.OrbitalSlices R]
    [G : BMSZ.LocalAssumptions.GradedTerms R]
    (d : R.PositiveDirection) (l : R.Lowered) (h : R.Generates ν M v) (hv : v ≠ 0)
    (O : D.Orbit) (e : D.pbw.av M = O.variety) :
    FirstIn B (R.denominator (R.profile M)) (R.degreeOf O) (R.gamma O) := by
  have : BMSZ.LocalAssumptions.Lowering R := ⟨l⟩
  have : BMSZ.LocalAssumptions.NegativeHeight R := ⟨R.height_of_positive d⟩
  have : BMSZ.LocalAssumptions.CyclicEstimate D.pbw := ⟨D.pbw.cyclic_growth⟩
  have he := R.half_dimension h O e
  have hb := he.le.trans (Sl.slices O).2.1
  have hx := (G.leading d ν M v hv h hb).2
  rw [he] at hx
  exact ⟨hx.1,hx.2.1,R.top_span_le d l h O e hx.2.2⟩

theorem simple_term [Sl : BMSZ.LocalAssumptions.OrbitalSlices R]
    [G : BMSZ.LocalAssumptions.GradedTerms R] [L : BMSZ.LocalAssumptions.OrdinaryBasis R]
    (g : RootGeometry R) (h : R.IsSimpleQuotient ν M)
    (O : D.Orbit) (e : D.pbw.av M = O.variety) :
    FirstIn B (R.denominator (R.profile M)) (R.degreeOf O) (R.gamma O) := by
  obtain ⟨v,hv,he,hg⟩ := h.2
  exact R.first_orbital (ν := ν) (R.positive_of_geometry g)
    (R.lowered_of_basis L.monomials) ⟨he,hg⟩ hv O e

end Flag.Roots
end BMSZ.Counting.Continuation.AV

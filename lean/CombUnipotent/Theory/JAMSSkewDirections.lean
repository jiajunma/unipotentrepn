import CombUnipotent.Theory.JAMSUnitaryLines

/-! # Real parts and actual lifted skew directions for every signature -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition
open BMSZ.Orbit BMSZ.Theory.Paper.JAMS

theorem skew_real_part {g : GroupLabel} (A : Sq g) :
    formSkew g ((1/2 : ℂ) • (A - formAdjoint g A)) := by
  apply (skew_iff_adjoint _).mpr
  rw [signature_adjoint_smul, signature_adjoint_sub, signature_adjoint_involutive]
  have h2 : conj (2 : ℂ) = (2 : ℂ) := by
    calc
      conj (2 : ℂ) = conj (1 + 1 : ℂ) := by norm_num
      _ = conj (1 : ℂ) + conj (1 : ℂ) := by rw [map_add]
      _ = (1 : ℂ) + 1 := by rw [map_one]
      _ = (2 : ℂ) := by norm_num
  have hc : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [map_div₀, map_one, h2]
  rw [hc, ← neg_sub A (formAdjoint g A), smul_neg]

theorem unitary_skew_direction {cv : Bool} {s : BMSZ.Orbit.Signs} {A : Sq (cv,s)} (hA : formSkew
    (cv,s) A) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv A ∈ directions (unitaryMatrix (cv := cv) (z :=
      s)) := by
  obtain ⟨c, hc, hp, _⟩ := skew_exp_lift hA
  let e : Sq (cv, s) ≃ₗ[ℝ] Mat (s.1 + s.2) :=
    Matrix.reindexLinearEquiv ℝ ℂ finSumFinEquiv finSumFinEquiv
  change e.toLinearMap A ∈ directions (unitaryMatrix (cv := cv) (z := s))
  apply matrix_path_direction e.toLinearMap A c hc
  intro t
  exact congrArg e (hp t)

end BMSZ.Theory.Paper.JAMS.Family

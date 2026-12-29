import CombUnipotent.Howe.Line
import CombUnipotent.Analysis.NativeTheta
import CombUnipotent.Analysis.IntegralTenSumSignature
import CombUnipotent.Analysis.IntegralTenZero

/-!
# Howe duality for every classical pair with zero symplectic space

The defining spaces identify the number of Schrödinger variables. The
oscillator for zero variables is a line, including on the full covers.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Module Symplectic Theory.GoodCoinvariant

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

theorem twice_dim : 2 * P.dim = S.sig.dim * A.sig.dim := by
  have h := P.model.basis.e.finrank_eq
  change finrank ℂ (Symplectic.CPhase P.dim) = finrank ℂ (S.V →ₗ[ℂ] A.V) at h
  simpa only [CPhase, finrank_pi, finrank_linearMap, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, S.rank, A.rank, Nat.mul_comm P.dim] using h

theorem dim_zero_iff : P.dim = 0 ↔ S.sig.dim = 0 ∨ A.sig.dim = 0 := by
  rw [← Nat.mul_eq_zero, ← P.twice_dim]
  omega

/-- Both directions of the graph and multiplicity one for the normalized
action. Neither a splitting of the covering groups nor a closure theorem
for smooth coinvariants is assumed. -/
theorem howe_zero (hz : S.sig.dim = 0 ∨ A.sig.dim = 0) : P.howePair.Howe := by
  have h : Nonempty (Model P.dim ≃L[ℂ] ℂ) := by
    rw [P.dim_zero_iff.mpr hz]
    exact model_zero
  obtain ⟨u⟩ := h
  apply Pair.howe_of_line (v := u.symm 1)
  intro w
  refine ⟨u w, ?_⟩
  change (w : Model P.dim) = u w • u.symm 1
  apply u.injective
  rw [map_smul, u.apply_symm_apply, smul_eq_mul, mul_one]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

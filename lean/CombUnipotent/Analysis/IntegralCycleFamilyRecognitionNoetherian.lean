import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionRow

/-! # Nilpotence on Noetherian modules over unrestricted coefficient rings -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An arbitrary ideal acts on a Noetherian module through a finite
subideal, in the sense of equality of their products with the module. -/
theorem finite_subideal [IsNoetherian R M] (I : Ideal R) :
    ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ J • (⊤ : Submodule R M) = I • (⊤ : Submodule R M) := by
  let S : Set (Submodule R M) :=
    {N | ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ J • (⊤ : Submodule R M) = N}
  have hs : S.Nonempty := ⟨_,⊥,Submodule.fg_bot,bot_le,rfl⟩
  have wf : WellFoundedGT (Submodule R M) := IsNoetherian.wf inferInstance
  obtain ⟨N,⟨J,hJ,hj,rfl⟩,hmax⟩ := wf.has_min S hs
  refine ⟨J,hJ,hj,le_antisymm (Submodule.smul_mono_left hj) (Submodule.smul_le.mpr ?_)⟩
  intro r hr x hx
  let L := J ⊔ Ideal.span {r}
  have hl : L ≤ I := sup_le hj (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr))
  have hm : L • (⊤ : Submodule R M) ∈ S :=
    ⟨L,Submodule.FG.sup hJ (Submodule.fg_span_singleton r),hl,rfl⟩
  have he : L • (⊤ : Submodule R M) ≤ J • (⊤ : Submodule R M) := by
    by_contra hn
    exact hmax _ hm (lt_of_le_not_ge (Submodule.smul_mono_left le_sup_left) hn)
  have hL : r ∈ L := Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton r))
  exact he (Submodule.smul_mem_smul hL hx)

theorem same_powers {I J : Ideal R}
    (h : J • (⊤ : Submodule R M) = I • (⊤ : Submodule R M)) (n : ℕ) :
    power M J n = power M I n := by
  unfold power
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    rw [pow_succ,pow_succ',mul_smul,mul_smul,h,← mul_smul,mul_comm,mul_smul,ih]

/-- Nilpotence from support in the absence of any finiteness
hypothesis on the coefficient ring or on the ideal. -/
theorem nilpotent_of_support [IsNoetherian R M] {I : Ideal R}
    (h : Module.support R M ⊆ PrimeSpectrum.zeroLocus (I : Set R)) :
    ∃ n, power M I n = ⊥ := by
  rw [Module.support_eq_zeroLocus,PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at h
  obtain ⟨J,hg,hj,he⟩ := finite_subideal (M := M) I
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hj.trans h) hg
  exact ⟨n,(same_powers he n).symm.trans (Cycle.power_iff.mpr hn)⟩

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

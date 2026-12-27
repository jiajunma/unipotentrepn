import CombUnipotent.Analysis.IntegralFockHalfProper

/-! # Continuous extension of a compact character to the positive polar section -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two ClassicalSpace
  SectionTen.Moment.Fock.Schrodinger Canonical.Action

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) [IsTopologicalGroup G] [T2Space G]

variable [IsTopologicalGroup K] [LocallyCompactSpace G]
  (hf : (X.cover.proj.ker : Set G).Finite)
  (χ : G → ℂ)
  (hm : ∀ a ∈ Kernel.compact X.defining.data.rep,
    ∀ b ∈ Kernel.compact X.defining.data.rep, χ (a*b) = χ a * χ b)
  (hc : Continuous fun k : Kernel.compact X.defining.data.rep ↦ χ k.val)

include hf hm hc in
theorem polar_character :
    ∃ z : G → ℂ, Continuous z ∧ ∀ k : Kernel.compact X.defining.data.rep,
      ∀ γ : ℝ → G, ∀ _ : SectionTen.Moment.Fock.Schrodinger.Axis X.defining.data.rep γ,
      ∀ t, z (k.val * γ t) = χ k.val := by
  have : Finite X.defining.data.rep.ker := X.finite_defining hf
  let w := Function.surjInv X.word_quotient.surjective
  let z (g) := χ (w g).1.val
  have he (p) : z (word X.inverterLift p) = χ p.1.val :=
    word_character χ hm (X.to_compact hf) (X.defining_surj C.inverter).choose_spec
      (Function.surjInv_eq X.word_quotient.surjective _)
  refine ⟨z,X.word_quotient.continuous_iff.mpr ?_,?_⟩
  · exact (hc.comp continuous_fst).congr fun p ↦ (he p).symm
  intro k γ U t
  rw [← he (k,γ (t/2))]
  have h : X.inverterLift.val * γ (t/2) = (γ (t/2))⁻¹ * X.inverterLift.val := by
    rw [U.conjugate X.inverter_matrix,U.inverse]
  change z _ = z (k.val * (γ (t/2) * X.inverterLift.val) * (X.inverterLift.val * γ (t/2))⁻¹)
  rw [h,mul_inv_rev,inv_inv,← mul_assoc k.val (γ (t/2)),← mul_assoc,mul_inv_cancel_right,mul_assoc,← U.add,add_halves]

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension

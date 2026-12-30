import CombUnipotent.LeviExtension.VectorTranslateFamily
import CombUnipotent.LeviExtension.ValueExpansion

/-! # Expressing a constant value through left translates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V} {s : Cover G Q}

/-- A constant value of a regular function is a finite combination of
its left translates with regular scalar coefficients. -/
theorem translate_expansion (hs : ClassicalCover s) (a : G) {x : G → U}
    (hx : x ∈ regular (CoverRing.ring s) U) :
    ∃ (n : ℕ) (t : Fin n → G) (b : Fin n → G → ℂ),
      (∀ i, b i ∈ CoverRing.ring s) ∧
      ∀ g, x a = ∑ i, b i g • x (t i * g) := by
  obtain ⟨n, u, b, hb, _, he⟩ := value_expansion (vector_translate_family hs a hx)
  refine ⟨n, fun i ↦ a * (u i)⁻¹, b, hb, fun g ↦ ?_⟩
  have h := congrFun (he g) g
  simp only [mul_assoc, inv_mul_cancel, mul_one, Finset.sum_apply, Pi.smul_apply] at h ⊢
  exact h

end BMSZ.Theory.LeviExtension.CompactBase

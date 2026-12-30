import CombUnipotent.LeviExtension.LaurentParameterKernel
import CombUnipotent.LeviExtension.LaurentSectionOnto
import CombUnipotent.LeviExtension.LaurentValueShift

/-! # Transport the parameter kernel equality through E -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {Ω V U : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup U] [Module Ω U]

/-- Transport the parameter kernel equality through E. -/
theorem laurent_evaluated_kernel (E : V ≃ₗ[Ω] (ℤ →₀ U)) (T : End Ω V)
    (hT : ∀ x : V, E (T x) = laurentShift Ω U (E x)) (c : Ω) (hc : c ≠ 0) :
    LinearMap.ker ((laurentSectionValue U c).comp E.toLinearMap) =
      LinearMap.range (T - c • (LinearMap.id : End Ω V)) := by
  have hker : LinearMap.ker (laurentSectionValue U c) =
      LinearMap.range (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))) :=
    laurent_parameter_kernel c hc
  have hinter : ∀ z : V, E ((T - c • (LinearMap.id : End Ω V)) z) =
      (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))) (E z) :=
    laurent_value_shift E T hT c
  apply le_antisymm
  · intro x hx
    have hx' := LinearMap.mem_ker.mp hx
    change laurentSectionValue U c (E x) = 0 at hx'
    have hEx : E x ∈ LinearMap.ker (laurentSectionValue U c) :=
      LinearMap.mem_ker.mpr hx'
    rw [hker] at hEx
    rcases hEx with ⟨y, hy⟩
    rcases E.surjective y with ⟨x₀, hx₀⟩
    refine ⟨x₀, ?_⟩
    apply E.injective
    calc
      E ((T - c • (LinearMap.id : End Ω V)) x₀) =
          (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))) (E x₀) :=
        hinter x₀
      _ = (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))) y := by
        rw [hx₀]
      _ = E x := hy
  · intro x hx
    rcases hx with ⟨x₀, hx₀⟩
    have hExrange : E x ∈
        LinearMap.range (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))) := by
      refine ⟨E x₀, ?_⟩
      calc
        (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))) (E x₀) =
            E ((T - c • (LinearMap.id : End Ω V)) x₀) := (hinter x₀).symm
        _ = E x := by rw [hx₀]
    have hExker : E x ∈ LinearMap.ker (laurentSectionValue U c) := by
      rw [hker]
      exact hExrange
    rw [LinearMap.mem_ker]
    change laurentSectionValue U c (E x) = 0
    exact LinearMap.mem_ker.mp hExker

end BMSZ.Theory.LeviExtension.Effective

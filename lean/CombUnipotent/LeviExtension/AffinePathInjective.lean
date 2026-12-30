import CombUnipotent.LeviExtension.EffectiveEntry
import CombUnipotent.LeviExtension.CenteredChartShift

/-! # Injectivity of Y implies injectivity of f -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι B : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : ↥U)
    [CommRing B] [Algebra ℂ B] (a : MvPolynomial ι ℂ →ₐ[ℂ] B)
    {S Ω : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    (q : MvPolynomial ι ℂ →ₐ[ℂ] S) (p : B →ₐ[ℂ] S) (j : S →ₐ[ℂ] Ω)

/-- Injectivity of Y implies injectivity of f. -/
theorem affine_path_injective [FiniteDimensional ℂ X] {D : Type}
    (f : D → MvPolynomial ι ℂ →ₐ[ℂ] S) (Y : D → Ω ⊗[ℂ] X)
    (hY : ∀ (d : D) (l : Dual ℂ X),
      j (f d (matrixChartPolynomial b (matrixChartEntry U (some l)))) =
        read l (Y d - ((1 : Ω) ⊗ₜ[ℂ] (u : X)))) :
    Function.Injective Y → Function.Injective f := by
  intro hYinj d e hfe
  apply hYinj
  have hsub : Y d - ((1 : Ω) ⊗ₜ[ℂ] (u : X)) =
      Y e - ((1 : Ω) ⊗ₜ[ℂ] (u : X)) := by
    apply read_ext
    intro l
    rw [← hY d l, ← hY e l, hfe]
  have hadd := congrArg
    (fun w : Ω ⊗[ℂ] X => w + ((1 : Ω) ⊗ₜ[ℂ] (u : X))) hsub
  simpa using hadd

end BMSZ.Theory.LeviExtension.Effective

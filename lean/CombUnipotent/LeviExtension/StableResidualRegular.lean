import CombUnipotent.LeviExtension.StableResidualOperator
import CombUnipotent.LeviExtension.ActionExtensionModule
import CombUnipotent.LeviExtension.ActionExtensionSource

/-! # The pure-tensor identity extends to every extended vector -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω B M : Type) [Field Ω] [Algebra ℂ Ω] [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]

/-- The pure-tensor identity extends to every extended vector. -/
theorem stable_residual_regular (e : M →ₗ[ℂ] Z) (b : B) (a : ℂ) (L : End ℂ Z)
    (h : ∀ m : M, e (b • m) = a • e m + L (e m)) (w : Ω) :
    letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
    ∀ x : Ω ⊗[ℂ] M,
      e.baseChange Ω (b • x - (algebraMap ℂ Ω a + w) • x) =
        L.baseChange Ω (e.baseChange Ω x) - w • e.baseChange Ω x := by
  letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
  intro x
  let F : (Ω ⊗[ℂ] M) →ₗ[Ω] (Ω ⊗[ℂ] Z) :=
    (e.baseChange Ω).comp
      (actionExtension Ω B M b -
        (algebraMap ℂ Ω a + w) • LinearMap.id)
  let G : (Ω ⊗[ℂ] M) →ₗ[Ω] (Ω ⊗[ℂ] Z) :=
    (L.baseChange Ω).comp (e.baseChange Ω) - w • (e.baseChange Ω)
  have hF (y : Ω ⊗[ℂ] M) :
      F y = e.baseChange Ω
        (b • y - (algebraMap ℂ Ω a + w) • y) := by
    simp only [F, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    have hs : b • y = actionExtension Ω B M b y :=
      action_extension_source Ω B M b y
    rw [← hs]
  have hG (y : Ω ⊗[ℂ] M) :
      G y = (L.baseChange Ω) (e.baseChange Ω y) -
        w • e.baseChange Ω y := by
    simp only [G, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply]
  have hFG : F = G := by
    apply LinearMap.ext
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
        rw [map_add, map_add, hy₁, hy₂]
    | tmul z m =>
        rw [hF, hG]
        simpa using
          (stable_residual_operator (Ω := Ω) (B := B) (M := M)
            (e := e) (b := b) (a := a) (L := L) (h := h)
            (w := w) (z := z) (m₀ := m))
  have hx : F x = G x := by
    rw [hFG]
  rw [hF, hG] at hx
  exact hx

end BMSZ.Theory.LeviExtension.Effective

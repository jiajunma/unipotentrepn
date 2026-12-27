import CombUnipotent.Cartans.RealMatrixPacketStandard
import CombUnipotent.Symmetric.Sums

/-! # The direct sum of the inducing lines in Counting, Theorem 4.5 -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (ρ : Representation ℂ G V)

/-- The full cross-group module on the right hand side of Theorem 4.5. -/
abbrev standardModule := directSum (fun c : T.C ↦ (T.row c).line.induced)

/-- The restriction of Theorem 4.5 to the specified integral group. -/
def IntegralModule : Prop := Nonempty (ρ.Equiv (T.standardModule.comp T.incl))

/-- An action of the full cross group extending the prescribed integral action
and realizing the isomorphism in Theorem 4.5. -/
def FullModule : Prop :=
  ∃ σ : Representation ℂ T.ambient V,
    σ.comp T.incl = ρ ∧ Nonempty (σ.Equiv T.standardModule)

theorem standardModule_character (g : G) :
    T.standardModule.character (T.incl g) = ∑ c, T.term c g :=
  Symmetric.char_sum _ _

theorem full_integral (h : T.FullModule ρ) : T.IntegralModule ρ := by
  obtain ⟨σ, rfl, ⟨e⟩⟩ := h
  exact ⟨Representation.Equiv.mk e.toLinearEquiv fun g ↦ e.1.2 (T.incl g)⟩

theorem integral_full (h : T.IntegralModule ρ) : T.FullModule ρ := by
  obtain ⟨e⟩ := h
  let u := e.symm.toLinearEquiv
  let σ : Representation ℂ T.ambient V :=
    (u.conjAlgEquiv ℂ).toMonoidHom.comp T.standardModule
  refine ⟨σ, ?_, ⟨Representation.Equiv.mk e.toLinearEquiv ?_⟩⟩
  · exact MonoidHom.ext fun g ↦ e.symm.conj_apply_self g
  · intro g
    apply LinearMap.ext
    intro v
    change e.toLinearEquiv (e.toLinearEquiv.symm (T.standardModule g (e.toLinearEquiv v))) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl

theorem standard_iff_integral_module [FiniteDimensional ℂ V] :
    T.Standard ρ ↔ T.IntegralModule ρ := by
  let _ : Finite G := Finite.of_injective T.incl T.inj
  rw [IntegralModule, ← CrossAction.char_iff, funext_iff]
  apply forall_congr'
  intro g
  rw [← T.standardModule_character g]
  rfl

theorem standard_iff_full_module [FiniteDimensional ℂ V] :
    T.Standard ρ ↔ T.FullModule ρ :=
  (T.standard_iff_integral_module ρ).trans ⟨T.integral_full ρ, T.full_integral ρ⟩

end BMSZ.Counting.Cartans.OrbitTable

import CombUnipotent.Theory.GoodIntegralOscillatorOrbit

/-! # Finite compact translates suffice for the full Hausdorff quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

namespace Functional

variable (D : Functional Ω)

/-- A statement about compact finite vectors on the actual oscillator.
The cyclic translates of the scalar distribution detect those classes. -/
def Detects : Prop :=
  ∀ v : Model n, FiniteOrbit R.native.K.subtype (residual Ω) (proj (Symplectic.source Ω) v) →
    (∀ k : R.native.K, D.ev ((Symplectic.target Ω).act k.val v) = 0) →
      v ∈ relations (Symplectic.source Ω)

theorem injective (h : D.Detects)
    (hs : ∀ g x, D.view x = 0 → D.view (residual Ω g x) = 0) :
    Function.Injective D.view := by
  let V : Invariant (residual Ω) := ⟨D.view.ker,D.view.isClosed_ker,hs⟩
  let Z : Invariant (residual Ω) := ⟨⊥,isClosed_singleton,fun _ x hx ↦ by
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]⟩
  let : UniformSpace (Space Ω) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Space Ω) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Space Ω) := complete Ω
  have hw := accepts_compact (dk := R.dk) (i := fun k ↦ (R.native.K.subtype k)⁻¹)
    (inverse_compact Ω)
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  refine closed_span (inverse_compact Ω) R.native.separates hw V Z ?_
  intro x hx hfin
  obtain ⟨v,rfl⟩ := (relations (Symplectic.source Ω)).mkQ_surjective x
  change (relations (Symplectic.source Ω)).mkQ v = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact h v hfin fun k ↦ DFunLike.congr_fun
    (show D.view (proj (Symplectic.source Ω) v) = 0 from hx) k

theorem multiplicity (hi : Function.Injective D.view) :
    IrreducibleMultiplicity R.native.K.subtype (residual Ω) := by
  intro E hE _ hs _ _
  let L : homSpace R.native.K.subtype (residual Ω) E →ₗ[ℂ] Module.Dual ℂ E := {
    toFun T := D.value.toLinearMap.comp T.val
    map_add' A B := by ext x; exact map_add D.value _ _
    map_smul' c A := by ext x; exact map_smul D.value _ _ }
  apply Module.Finite.of_injective L
  intro A B h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply hi
  apply ContinuousMap.ext
  intro k
  let y : E := ⟨fun a ↦ x.val (a*k),hs k _ x.prop⟩
  exact (congrArg D.value (A.property k x y (fun _ ↦ rfl))).symm.trans
    ((LinearMap.congr_fun h y).trans (congrArg D.value (B.property k x y (fun _ ↦ rfl))))

end Functional
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

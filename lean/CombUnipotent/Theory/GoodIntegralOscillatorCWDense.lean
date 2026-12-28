import CombUnipotent.Theory.GoodIntegralOscillatorCWProjection

/-! # Compact-finite vectors in every closed invariant subspace -/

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

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

variable {R : ClassicalGroup} {X : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  {π : R.G →* (X →L[ℂ] X)}

namespace ModuleOf

open StarExact.Decay

theorem accepts (h : ModuleOf R π) :
    Accepts R.dk (fun k ↦ (R.native.K.subtype k)⁻¹) π {κ | Continuous κ} := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := h.frechet
  exact accepts_compact h.inverse

theorem dense (h : ModuleOf R π) : Dense (finiteSpace R.native.K.subtype π : Set X) := by
  obtain ⟨_,_,_,_⟩ := h.frechet
  exact finite_dense h.inverse h.accepts

theorem nonzero (h : ModuleOf R π) (N : Submodule ℂ X) (hc : IsClosed (N : Set X))
    (hs : ∀ g x, x ∈ N → π g x ∈ N) (hn : N ≠ ⊥) :
    ∃ x ∈ N, x ≠ 0 ∧ FiniteOrbit R.native.K.subtype π x := by
  have hd := (h.sub N hc hs).dense
  have := h.frechet.t2
  by_contra! he
  apply hn
  apply le_bot_iff.mp
  intro x hx
  have h' : (finiteSpace R.native.K.subtype (restricted π N hs) : Set N) ⊆
      {v | v.val = 0} := by
    intro v hv
    by_contra hy
    exact he v v.prop hy (FiniteOrbit.map (σ := restricted π N hs) N.subtypeL
      (fun _ _ ↦ rfl) hv)
  exact closure_minimal h' (isClosed_eq continuous_subtypeVal continuous_const) (hd ⟨x,hx⟩)

end ModuleOf
end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

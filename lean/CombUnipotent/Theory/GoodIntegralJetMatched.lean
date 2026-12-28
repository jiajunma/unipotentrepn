import CombUnipotent.Theory.GoodIntegralJetSections

/-! # The differentiated scalar and vector operators are matched -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical

namespace Directional

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W]
open Derivative

variable {G H E F : Type*} [Group G] [Group H] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} (M : Induction.Model H H F W χ ρ)

abbrev Axis (H : Type*) [Group H] [TopologicalSpace H] :=
  {d : ℝ → H // Direction d}

namespace VectorDerivatives

variable {M} (h : VectorDerivatives M)

def D (d : Axis H) : W →L[ℂ] W := (generator M h d.val d.prop).choose

omit [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F] in
theorem value (d : Axis H) (w y) (l : E →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ l (M.fib.ev y (M.R (d.val t) w))) (l (M.fib.ev y (h.D d w))) 0 :=
  (generator M h d.val d.prop).choose_spec w y l

omit [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F] in
theorem commute (d : Axis H) (g : G) (w : W) :
    h.D d (M.δ g w) = M.δ g (h.D d w) := by
  have := SectionTen.Moment.separating (X := E)
  apply M.fib.separate
  intro y
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  have h₁ := h.value d (M.δ g w) y l
  simp only [← M.commuting,M.fib.action] at h₁ ⊢
  exact h₁.unique (h.value d w _ (l.comp (χ g • ρ g)))

theorem matched (hw : InfinitesimalAction M.L) (ev : H → F →L[ℂ] ℂ)
    (he : ∀ y f, ev y f = M.value f y) (d : Axis H) :
    ∃ A ∈ generators M.L {d | Direction d}, Matched M A (h.D d) := by
  obtain ⟨A,hA,hA'⟩ := infinitesimal_operator hw d.val d.prop
  refine ⟨A,⟨d.val,d.prop,hA⟩,⟨?_,h.commute d⟩⟩
  have := SectionTen.Moment.separating (X := E)
  intro x f
  apply M.fib.separate
  intro y
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  apply (h.value d _ y l).unique
  simp only [(Matched.right M _).pure,M.pure,map_smul,smul_eq_mul,← he]
  exact (hA' f (ev y)).mul_const _

end VectorDerivatives
end Directional

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Analysis.OpenCellCompactTenKernel

/-! # The diagonal character is trivial for both symplectic sources -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Diagonal
variable {I : Type*}


namespace Forms
variable (W : Forms Y T I) (M : Hyperbolic.Space W.b)
  (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y)
  (hd : ∀ x y, W.d x y = M.form x y)
variable {K : Type*} [Group K] {i : K →* J}
  (R : Diagonal Y P T a b)
open ContinuousLinearMap Cayley OneParam
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  (hI : W.Image i b)
variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace J] [SecondCountableTopology J]
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)

include W M R hR hd hI hs E in
omit [T2Space J] [T2Space H] [IsTopologicalGroup H] in
theorem diagonal_symplectic (hY : Stabilizers Y i₁ j₁) (h : DefiningType A T)
    (ha : Function.Injective a) (hb : Function.Injective b) (hm : Function.Injective m)
    (hc : Continuous T) (ha' : Continuous a) (hb' : Continuous b) (hm' : Continuous m)
    (hψ : Continuous ψ)
    {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] (C : ClassicalSpace V₁)
    (hε : C.ε = -1) (hd₁ : C.d = -1) (e : V₁ ≃ₗ[ℝ] U)
    (π : G →* C.realGroup) (hπ : Function.Surjective π)
    (hA : ∀ g x, A g (e x) = e ((π g).val x)) (g : G) :
    ψ (diagonalLift R g) = 1 := by
  have hk : IsCompact {g | A g = 1} := by
    apply Set.Finite.isCompact
    apply (h.finite.preimage ha.injOn).subset
    intro g hg
    change T (a g) = 1
    exact ContinuousLinearMap.ext (fun x ↦ by rw [R.left,show A g = 1 from hg]; rfl)
  have hp := proper_matrix A (continuous_left R hc ha')
    (closed_middle Y hY (W.closed_right M hj hd R hI)) hk
  let χ := ψ.comp (diagonalLift R)
  have hχ : Continuous χ := hψ.comp (diagonal_continuous R ha' hb' hm')
  apply sign_trivial (χ := χ) hp.isClosedMap
    (Symplectic.matrix_preconnected hd₁ e A hε π hπ hA) hχ
    (W.quadratic_type M hR hj hd R hI hs E ψ hc h (fun _ ↦ rfl)) _ g
  intro t ht
  change ψ (diagonalLift R t) = 1
  rw [diagonal_kernel R h ha hb hm ht,map_one]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell

import CombUnipotent.Analysis.OpenCellCompactCayleySmooth

/-! # The transverse inputs of Theorem 7.5 from the matrix models -/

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
open ContinuousLinearMap Cayley
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  (hI : W.Image i b)
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)

variable [LocallyCompactSpace H] [LocallyCompactSpace J]
  [SecondCountableTopology H] [SecondCountableTopology J]

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace H]
  [LocallyCompactSpace J] [SecondCountableTopology H] [SecondCountableTopology J]
  [FiniteDimensional ℝ Z] in
theorem tangent_complete : CompleteSpace (W.tangent M) :=
  FiniteDimensional.completeSpace ℝ _

include E hR hd hs hI R in
theorem transverse_input (hc : Continuous T) (hb : Continuous b)
    (hk : {g | T g = 1}.Finite) (hk' : {h | B h = 1}.Finite) :
    ∃ S : Extension.Transverse b P T B (W.tangent M),
      ∀ c : P →* ℂ, Continuous c → DifferentiableAt ℝ (c ∘ S.left) 0 := by
  have hp := W.proper_ambient M hj hd hI hc hk.isCompact
  have hq := proper_matrix B (continuous_right R hc hb) (W.closed_right M hj hd R hI) hk'.isCompact
  obtain ⟨S,hS⟩ := W.transverse M hj hd R hI hp hq hk hk'
  refine ⟨S,?_⟩
  exact W.smooth_at_matrix M hR hj hd R hI hs E hp hk S.left_zero S.left_cont
    hS.hasFDerivAt.differentiableAt
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell

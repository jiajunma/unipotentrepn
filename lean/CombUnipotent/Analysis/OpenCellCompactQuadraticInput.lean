import CombUnipotent.Analysis.OpenCellCompactQuadraticProjection

/-! # The quadratic hypothesis of (7.13) from faithful and double covers -/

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
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
variable {K : Type*} [Group K] {i : K →* J}
open ContinuousLinearMap
variable (R : Diagonal Y P T a b)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)
variable [TopologicalSpace J] (hI : W.Image i b) (ht : IsProperMap T)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [TopologicalSpace J] in
theorem double_kernel (z : J) (hk : ∀ t, T t = 1 → t = 1 ∨ t = z) :
    ∀ t, T t = 1 → t ^ 2 = 1 := by
  intro t ht
  rcases hk t ht with rfl | rfl
  · rw [one_pow]
  · rcases hk (t*t) (by rw [map_mul,ht,one_mul]) with h | h
    · exact (sq _).trans h
    · have : t = 1 := mul_left_cancel (h.trans (mul_one _).symm)
      rw [this,one_pow]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem compact_kernel (z : J) (hk : ∀ t, T t = 1 → t = 1 ∨ t = z) :
    IsCompact {t | T t = 1} := by
  have h : {t | T t = 1} ⊆ ({1,z} : Set J) := fun t ht ↦ hk t ht
  exact ((Set.finite_singleton z).insert 1 |>.subset h).isCompact

variable [IsTopologicalGroup J] [LocallyCompactSpace J] [SecondCountableTopology J]

include E hR hd hs R hI in
theorem quadratic_faithful (hc : Continuous T) (hf : Function.Injective T)
    (g : G) : ψ (diagonalLift R g) ^ 2 = 1 := by
  have hk (t : J) (ht : T t = 1) : t = 1 := hf (ht.trans (map_one _).symm)
  have hk' := compact_kernel (T := T) 1 (fun t h ↦ Or.inl (hk t h))
  have hp := W.proper_ambient M hj hd hI hc hk'
  apply W.quadratic_linear M hR hj hd hs R E ψ hI hp _ g
  intro p h
  rw [show p = 1 from Subtype.ext (hk p h),map_one]

include E hR hd hs R hI in
theorem quadratic_metaplectic (hc : Continuous T)
    (z : J) (hk : ∀ t, T t = 1 → t = 1 ∨ t = z)
    {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] (C : ClassicalSpace V₁)
    (hε : C.ε = -1) (hd₁ : C.d = -1) (e : V₁ ≃ₗ[ℝ] U)
    (π : G →* C.realGroup) (hπ : Function.Surjective π)
    (hA : ∀ g x, A g (e x) = e ((π g).val x)) (g : G) :
    ψ (diagonalLift R g) ^ 2 = 1 := by
  have hp := W.proper_ambient M hj hd hI hc (compact_kernel z hk)
  exact W.quadratic_cover M hR hj hd hs R E ψ hI hp (double_kernel z hk)
    (Symplectic.matrix_preconnected hd₁ e A hε π hπ hA) g
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell

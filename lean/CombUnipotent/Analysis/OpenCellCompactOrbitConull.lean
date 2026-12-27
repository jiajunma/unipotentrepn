import CombUnipotent.Analysis.OpenCellCompactOrbitOpen

/-! # A full measure result for the open orbit -/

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
variable {K Ω : Type*} [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
  (R : OrbitModel P p i δ dk) (M : Diagonal Y P T a b)
include R M

/- Each component of the compact subgroup contains an element preserving
the second summand. No connectedness of the whole group is required. -/
omit M R [TopologicalSpace J] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
def Components (i : K →* J) (T : J →* ((U × D) →L[ℝ] (U × D))) : Prop :=
  ∀ k, ∃ t ∈ connectedComponent (1 : K), ∀ v, (T (i (k⁻¹*t)) (0,v)).1 = 0

omit M R [TopologicalSpace J] [MeasurableSpace K] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem Components.connected [PreconnectedSpace K] (i : K →* J)
    (T : J →* ((U × D) →L[ℝ] (U × D))) : Components i T := by
  refine fun k ↦ ⟨k,by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,fun v ↦ ?_⟩
  rw [inv_mul_cancel,map_one,map_one]; rfl

omit M R [TopologicalSpace J] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U]
  [FiniteDimensional ℝ Z] in
theorem minor_ne_zero (Y : Gram.Witt Q A B Z) {t : J}
    (ht : ∀ v, (T t (0,v)).1 = 0) : minor Y T t ≠ 0 := by
  let e := (LinearMap.fst ℝ U D).comp ((T t⁻¹).toLinearMap.comp (LinearMap.inl ℝ U D))
  have h : ((first Y T t).comp (LinearMap.inl ℝ U Z)).comp e = LinearMap.id := by
    apply LinearMap.ext
    intro u
    let x := T t⁻¹ (u,0)
    have hn : plane Y x.1 0 = x + (0,Y.j x.1 - x.2) := by
      ext <;> simp [plane]
    change (T t (plane Y x.1 0)).1 = u
    rw [hn,map_add,Prod.fst_add,ht,add_zero]
    change ((T t * T t⁻¹) (u,0)).1 = u
    rw [← map_mul,mul_inv_cancel,map_one]; rfl
  have he := congrArg LinearMap.det h
  rw [LinearMap.det_comp,LinearMap.det_id] at he
  exact left_ne_zero_of_mul_eq_one he

omit [FiniteDimensional ℝ Z] in
theorem conull [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [BorelSpace K] [SecondCountableTopology K] [IsFiniteMeasure dk] [dk.IsMulLeftInvariant]
    (W : Forms Y T I) (he : W.Extends) (hT : Continuous T)
    (hc : Components i T) (hD : Double P δ a b m) :
    ∀ᵐ k ∂dk, ∃ z, p (i k) = p (lift a b j z) := by
  have hm := (minor_cont Y hT).comp R.compact
  have hn : ∀ k, ∃ t ∈ connectedComponent (1 : K),
      Complex.ofReal (minor Y T (i (k⁻¹ * t))) ≠ 0 := by
    intro k
    obtain ⟨t,ht,h⟩ := hc k
    exact ⟨t,ht,Complex.ofReal_ne_zero.mpr (minor_ne_zero Y h)⟩
  filter_upwards [ZeroSet.conull dk (Complex.continuous_ofReal.comp hm)
    (finite_minor i Y T) hn] with k hk
  have hh : minor Y T (i k)⁻¹ ≠ 0 := by
    rw [← map_inv]
    exact Complex.ofReal_ne_zero.mp hk
  have hs := mem R M W he hh
  rw [← range_eq R M hD] at hs
  obtain ⟨z,hz⟩ := hs
  exact ⟨z,hz.symm⟩

end Diagonal
end Compact
end BMSZ.Analysis.OpenCell

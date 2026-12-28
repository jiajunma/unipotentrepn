import CombUnipotent.Theory.GoodOscillatorSkew

/-! # First order scalar derivatives depend linearly on the matrix tangent -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open NormedSpace ContinuousLinearMap

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M]
  (T : G →* M) (V : Submodule ℝ M)

/-- A first order right derivative in each one-parameter group suffices
to differentiate along any matrix curve through the identity. -/
def Tangents : Prop :=
  ∀ f : G → ℂ, Extension.order {d | Direction d} f 1 →
    ∃ L : M →L[ℝ] ℂ, ∀ d : ℝ → G, d 0 = 1 → ContinuousAt d 0 →
      ∀ Y, HasDerivAt (T ∘ d) Y 0 → HasDerivAt (f ∘ d) (L Y) 0

theorem tangents (hc : Continuous T) (hk : {g | T g = 1}.Finite)
    (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V) : Tangents T := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨u,hu,hd⟩ := word T V he
  obtain ⟨C⟩ := skew_frame T V hc hk hr hu.zero hd
  have hs : HasStrictFDerivAt (skew : M → M) (ContinuousLinearMap.id ℝ M) (T 1) := by
    rw [map_one]
    exact skew_derivative
  obtain ⟨v,hv,_,hright,hder⟩ := C.inverse (hs.continuousAt.comp hc.continuousAt)
    hu.continuous.continuousAt hu.zero
  intro f hf
  obtain ⟨L,_,hL⟩ := hu.first (n := 0) hf (fun _ : ℝ ↦ (1:G))
    (fun _ _ ↦ contDiff_const)
  refine ⟨(L 1).comp (C.rank.symm.toContinuousLinearMap.comp C.proj),?_⟩
  intro d h0 hcont Y hy
  have hy' : HasDerivAt ((skew ∘ T) ∘ d) Y 0 := by
    have hh : HasFDerivAt (skew : M → M) (ContinuousLinearMap.id ℝ M) ((T ∘ d) 0) := by
      rw [Function.comp_apply,h0]
      exact hs.hasFDerivAt
    exact hh.comp_hasDerivAt 0 hy
  have hv₀ : (v ∘ d) 0 = 0 := by rw [Function.comp_apply,h0,hv]
  have h₁ : HasFDerivAt (f ∘ u) (L 1) ((v ∘ d) 0) := by
    rw [hv₀]
    simpa only [one_mul] using! hL 1
  apply (h₁.comp_hasDerivAt 0 (hder d Y h0 hy')).congr_of_eventuallyEq
  have ht : Tendsto d (𝓝 0) (𝓝 1) := h0 ▸ hcont.tendsto
  filter_upwards [ht.eventually hright] with t ht'
  simp only [Function.comp_apply,ht']

end BMSZ.Theory.GoodOscillator

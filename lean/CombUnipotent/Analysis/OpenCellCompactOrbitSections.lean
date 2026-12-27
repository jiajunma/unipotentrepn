import CombUnipotent.Analysis.OpenCellCompactOrbitCharacter

/-! # Scalar covariance and its restriction to the open cell -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
variable {J K Ω : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [TopologicalSpace Ω] [MeasurableSpace K]
  {P : Subgroup J} {p : J → Ω} {i : K →* J} {δ : J → ℝ≥0} {dk : Measure K}
open Induction Induction.Packing Kernel

theorem Chart.smul {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] {ν : Measure X} {P : Set (ℝ → X)}
    {c : ℝ≥0} (h : Chart ν P) (hc : 0 < c) : Chart (c • ν) P := by
  obtain ⟨ps,C,hC,h⟩ := h.exists_box
  refine ⟨ps,C/(c : ℝ),div_nonneg hC c.coe_nonneg,fun f hf ↦ ?_⟩
  rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,← mul_assoc,
    div_mul_cancel₀ _ (NNReal.coe_ne_zero.mpr hc.ne')]
  exact h _ hf

variable {H S F Z V X I : Type*} [Group H] [Group S] [TopologicalSpace H]
  [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup Z] [Module ℂ Z] [UniformSpace Z]
  {l : F →L[ℂ] C(K,ℂ)} {f : F → H → ℂ} {b : H →* J}
  {η : S →* H} {pr : H → X} {C : Bundle pr I V} {θ : S → ℂ}

namespace Values
variable (L : Values P i b l f) (R : OrbitModel P p i δ dk)
include L

include R in
omit [TopologicalSpace H] in
theorem faithful (h : Function.Injective L.value) : Function.Injective l := by
  intro x y he
  apply h
  funext t
  obtain ⟨k,hk⟩ := R.onto (p t)
  rw [L.compare R hk.symm,he,L.compare R hk.symm]

omit [TopologicalSpace J] [MeasurableSpace K] in
theorem scalar_covariance (hC : Cosets C η θ)
    (hs : ∀ s, b (η s) ∈ P) (hθ : ∀ s, L.scalar (b (η s)) = θ s)
    (x : F) (y z : H) (h : pr y = pr z) : f x y = C.C y z * f x z := by
  obtain ⟨s,e⟩ := (hC.quotient _ _).mp h.symm
  have h₁ := hC.normalized s z
  rw [show η s⁻¹ * z = y by rw [e,map_inv,inv_mul_cancel_left]] at h₁
  have he : f x z = θ s * f x y := by
    rw [e,← L.target,map_mul,L.left _ (hs s),hθ,L.target]
  rw [he,← mul_assoc,mul_comm (C.C _ _),h₁,one_mul]

def principal (hC : Cosets C η θ)
    (hs : ∀ s, b (η s) ∈ P) (hθ : ∀ s, L.scalar (b (η s)) = θ s)
    {π : J →* (F →L[ℂ] F)} (hπ : ∀ g x t, L.value (π g x) t = L.value x (t*g))
    (h : Function.Injective L.value) (hc : ∀ x n, ContDiff ℝ ∞ (fun z ↦ f x (C.lift n z)))
    {w : Z → H → ℂ} {a : Z →L[ℂ] F} (he : ∀ x y, f (a x) y = w x y)
    (R : OrbitModel P p i δ dk) : Principal w a l C (π ∘ b) where
  value := f
  smooth := fun x ↦ ⟨L.scalar_covariance hC hs hθ x,hc x⟩
  extension := he
  right h₁ x y := by rw [Function.comp_apply,← L.target,hπ,← map_mul,L.target]
  faithful := L.faithful R h

end Values
end Compact
end BMSZ.Analysis.OpenCell

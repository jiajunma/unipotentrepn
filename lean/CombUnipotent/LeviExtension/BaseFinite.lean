import CombUnipotent.LeviExtension.BaseConvolution

/-! # Recovering finite vectors from the uniform closure -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open MeasureTheory Module Analysis Analysis.OpenCell Analysis.OpenCell.Frechet

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [NeZero μ]

include μ in
/-- A finite vector in the closure already belongs to a locally finite
left invariant subspace. The subspace itself need not be closed. -/
theorem finite_in_closure (P : Submodule ℂ C(K,ℂ))
    (hs : ∀ k f, f ∈ P → left K k f ∈ P)
    (hp : ∀ f ∈ P, FiniteDimensional ℂ (Howe.orbit (left K) f))
    (f : C(K,ℂ)) (hf : FiniteDimensional ℂ (Howe.orbit (left K) f))
    (hc : f ∈ closure (P : Set C(K,ℂ))) : f ∈ P := by
  obtain ⟨L,hL⟩ := Howe.reproducing_coefficient (left K) f (left_continuous f) μ
  let b : C(K,ℂ) := ⟨_,Howe.continuous_coefficient (left K) f (left_continuous f) L⟩
  obtain ⟨A,hA,he⟩ := finite_average μ b (Howe.finite_coefficient (left K) f L)
  have hfix : A f = f := (he f).unique fun M ↦
    ⟨(he f M).1,by simp only [map_smul,smul_eq_mul]; exact hL M⟩
  have hi : P.map A.toLinearMap ≤ P := by
    rintro _ ⟨u,hu,rfl⟩
    have := hp u hu
    have h : Howe.orbit (left K) u ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact hs k u hu
    exact h (Howe.represents_mem (he u) (Howe.orbit (left K) u).isClosed_of_finiteDimensional
      (fun k ↦ Submodule.smul_mem _ _ (Howe.orbit_mem _ _ k)))
  have : FiniteDimensional ℂ (P.map A.toLinearMap) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range A.toLinearMap) (by
      rintro _ ⟨u,_,rfl⟩
      exact ⟨u,rfl⟩)
  have hm : A f ∈ P.map A.toLinearMap := by
    refine closure_minimal ?_
      ((P.map A.toLinearMap).isClosed_of_finiteDimensional.preimage A.continuous) hc
    exact fun u hu ↦ ⟨u,hu,rfl⟩
  rw [hfix] at hm
  exact hi hm

end BMSZ.Theory.LeviExtension.CompactBase

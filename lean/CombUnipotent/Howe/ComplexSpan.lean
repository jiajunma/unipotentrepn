import CombUnipotent.Howe.CompactSpan

/-!
# Complex span of the compact action on a classical space

The real form is fixed by conjugation with J, including quaternionic
J. The commutant of L is stable under this conjugation. Decomposing an
endomorphism into its two real parts therefore gives the complex span
of the full compact group.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module Complex
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

def centralizerL : Submodule ℂ (End ℂ V) where
  carrier := {a | ∀ x, C.L (a x) = a (C.L x)}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun ha hb x ↦ by simp [ha x, hb x]
  smul_mem' := fun c _ ha x ↦ by simp [ha x]

variable {C} {a : End ℂ V}

theorem centralizerL_sigma (ha : a ∈ C.centralizerL) : C.sigma a ∈ C.centralizerL := by
  intro x
  obtain ⟨z, rfl⟩ := C.J_surjective x
  rw [C.sigma_J, ← C.comm, ← C.comm, C.sigma_J, ha z]

theorem centralizerL_split (ha : a ∈ C.centralizerL) :
    ∃ b ∈ C.compactMatrices, ∃ c ∈ C.compactMatrices, a = b + I • c := by
  let b := (2 : ℂ)⁻¹ • (a + C.sigma a)
  let c := (2 : ℂ)⁻¹ • I • (C.sigma a - a)
  have hj (x : V) : C.J (C.sigma a x) = a (C.J x) := by
    rw [← C.sigma_J, C.sigma_sq]
  have hb : C.IsReal b := by
    intro x
    simp only [b, LinearMap.smul_apply, LinearMap.add_apply, map_smulₛₗ, map_inv₀,
      map_ofNat, map_add, hj, C.sigma_J, add_comm]
  have hc : C.IsReal c := by
    intro x
    simp only [c, LinearMap.smul_apply, LinearMap.sub_apply, map_smulₛₗ, map_inv₀,
      map_ofNat, map_sub, hj, C.sigma_J, Complex.conj_I, neg_smul]
    rw [← smul_neg, neg_sub]
  have hs := centralizerL_sigma ha
  refine ⟨b, ⟨hb, C.centralizerL.smul_mem _ (C.centralizerL.add_mem ha hs)⟩,
    c, ⟨hc, C.centralizerL.smul_mem _ (C.centralizerL.smul_mem _
      (C.centralizerL.sub_mem hs ha))⟩, ?_⟩
  dsimp [b, c]
  rw [smul_comm I (2 : ℂ)⁻¹, smul_smul I I, I_mul_I]
  module

variable (C) [FiniteDimensional ℂ V]

theorem compact_complex_span :
    Submodule.span ℂ (Set.range fun k : C.compactGroup ↦ k.val.toLinearMap) = C.centralizerL := by
  let S := Submodule.span ℂ (Set.range fun k : C.compactGroup ↦ k.val.toLinearMap)
  have hr : C.compactMatrices ≤ S.restrictScalars ℝ := by
    rw [← C.compact_linear_span]
    exact Submodule.span_le.mpr fun _ h ↦ Submodule.subset_span h
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨g, rfl⟩
    exact g.prop.2
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := centralizerL_split ha
  exact S.add_mem (hr hb) (S.smul_mem I (hr hc))

end BMSZ.ClassicalSpace

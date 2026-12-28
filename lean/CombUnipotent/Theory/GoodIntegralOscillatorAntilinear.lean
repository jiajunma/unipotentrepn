import CombUnipotent.Theory.GoodIntegralOscillatorSmaller

/-! # Descending an antilinear homeomorphism to closed coinvariants -/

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

open RootDensity ActualMargins ClassicalSpace CompactFrame

namespace Opposite

variable {S T R : ClassicalGroup} {l m : ℕ}

namespace Quotient

variable {V W I J : Type*}
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul ℂ V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℂ W]
  {a : I → V →L[ℂ] V} {b : J → W →L[ℂ] W}
  (E : V ≃L⋆[ℂ] W)

def Related (a : I → V →L[ℂ] V) (b : J → W →L[ℂ] W) :=
  ∀ i, ∃ j, ∀ x, E (a i x) = b j (E x)

variable (h : Related E a b)

include h in
theorem stable : relations a ≤ (relations b).comap E.toLinearEquiv.toLinearMap := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,x,rfl⟩
    obtain ⟨j,hj⟩ := h i
    change E (a i x - x) ∈ relations b
    rw [map_sub,hj]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j,E x,rfl⟩)
  exact (relations_closed b).preimage E.continuous

def desc : (V ⧸ relations a) →L⋆[ℂ] (W ⧸ relations b) where
  toLinearMap := (relations a).mapQ (relations b) E.toLinearEquiv.toLinearMap (stable E h)
  cont := (relations a).isQuotientMap_mkQ.continuous_iff.mpr
    ((relations b).continuous_mkQ.comp E.continuous)

theorem desc_mk (x : V) : desc E h ((relations a).mkQ x) = (relations b).mkQ (E x) := rfl

variable (k : Related E.symm b a)

def equivalence : (V ⧸ relations a) ≃L⋆[ℂ] (W ⧸ relations b) where
  toFun := desc E h
  invFun := desc E.symm k
  left_inv x := by
    obtain ⟨x,rfl⟩ := (relations a).mkQ_surjective x
    rw [desc_mk,desc_mk,E.symm_apply_apply]
  right_inv y := by
    obtain ⟨y,rfl⟩ := (relations b).mkQ_surjective y
    rw [desc_mk,desc_mk,E.apply_symm_apply]
  map_add' := map_add _
  map_smul' := map_smulₛₗ _
  continuous_toFun := (desc E h).continuous
  continuous_invFun := (desc E.symm k).continuous

theorem equivalence_mk (x : V) :
    equivalence E h k ((relations a).mkQ x) = (relations b).mkQ (E x) := rfl

end Quotient
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

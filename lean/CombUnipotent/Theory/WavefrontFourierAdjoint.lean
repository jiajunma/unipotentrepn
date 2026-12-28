import CombUnipotent.Theory.WavefrontFourierInvariant

/-! # Adjoint action on the real Lie algebra -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

theorem compactConj_real (k : C.compactGroup) (x : realLie C) :
    compactConj k x.val ∈ realLie C := by
  have hk : Preserves C C k.val := ⟨rfl,rfl,k.prop.1.1,k.prop.1.2⟩
  change RealElement C (chart.symm (chart (k.val.conj (chart.symm x.val))))
  rw [LinearEquiv.symm_apply_apply]
  exact (Conjugate.of_preserves hk _).realElement x.prop

def realConj (k : C.compactGroup) : realLie C ≃L[ℝ] realLie C :=
  let A := ((compactConj k).toLinearEquiv.toLinearMap.comp (realLie C).subtype).codRestrict
    (realLie C) (compactConj_real k)
  (LinearEquiv.ofInjectiveEndo A
    (fun _ _ h ↦ Subtype.ext ((compactConj k).injective (congrArg Subtype.val h))))
    |>.toContinuousLinearEquiv

theorem realConj_val (k : C.compactGroup) (x : realLie C) :
    (realConj k x).val = compactConj k x.val := rfl

theorem compactConj_one (x : Chart V) : compactConj (1 : C.compactGroup) x = x := by
  change chart ((1 : C.compactGroup).val.conj (chart.symm x)) = _
  exact chart.apply_symm_apply x

theorem compactConj_mul (k l : C.compactGroup) (x : Chart V) :
    compactConj (k*l) x = compactConj k (compactConj l x) := by
  change chart ((k*l).val.conj (chart.symm x)) =
    chart (k.val.conj (chart.symm (chart (l.val.conj (chart.symm x)))))
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem realConj_continuous (C : ClassicalSpace V) :
    Continuous fun p : C.compactGroup × realLie C ↦ realConj p.1 p.2 := by
  apply continuous_induced_rng.mpr
  exact ((compactConj_continuous C).comp continuous_fst).clm_apply
    (continuous_subtypeVal.comp continuous_snd)

theorem realConj_haar (μ : Measure (realLie C)) [μ.IsAddHaarMeasure] (k : C.compactGroup) :
    μ.map (realConj k) = μ := by
  refine compact_haar_map (realConj (C := C)) ?_ ?_ (realConj_continuous C) μ k
  · intro x
    exact Subtype.ext ((realConj_val _ _).trans (compactConj_one x.val))
  intro u v x
  apply Subtype.ext
  rw [realConj_val,realConj_val,realConj_val,compactConj_mul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs

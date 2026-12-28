import CombUnipotent.Theory.GoodIntegralOscillatorTubeFiniteness

/-! # An elementary finite expansion on the compact group -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MeasureTheory Module
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Tube
namespace FiniteFunction
open FineSections

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {f : K → ℂ}

def translates (f : K → ℂ) := Submodule.span ℂ (Set.range fun k x ↦ f (x*k))

structure Expansion (f : K → ℂ) where
  n : ℕ
  l : Fin n → K → ℂ
  r : Fin n → K → ℂ
  left : ∀ i, Continuous (l i)
  right : ∀ i, Continuous (r i)
  mem : ∀ i, l i ∈ translates f
  product : ∀ x y, f (x*y) = ∑ i, l i x * r i y

theorem expansion (h : FiniteFunction f) : Nonempty (Expansion f) := by
  let F : C(K,ℂ) := ⟨f,h.cont⟩
  let S := FineSections.orbit F
  have : FiniteDimensional ℂ S := FineSections.orbit_finite (f := F) h.finite
  let b := finBasis ℂ S
  let ρ (x : K) : S := ⟨FineSections.right x F,orbit_stable x (orbit_mem F)⟩
  have hρ : Continuous ρ := by
    have ht : Continuous (fun k ↦ FineSections.right k F) :=
      ContinuousMap.continuous_of_continuous_uncurry _ (F.continuous.comp
        (continuous_snd.mul continuous_fst))
    exact ht.subtype_mk _
  let T : C(K,ℂ) →ₗ[ℂ] (K → ℂ) := FunLike.coeLinearMap ℂ C(K,ℂ)
  have he : S ≤ (translates f).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨k,rfl⟩
  refine ⟨finrank ℂ S,fun i ↦ T (b i).val,fun i y ↦ b.coord i (ρ y),
    fun i ↦ (b i).val.continuous,
    fun i ↦ (b.coord i).continuous_of_finiteDimensional.comp hρ,
    fun i ↦ he (b i).prop,fun x y ↦ ?_⟩
  have ha := congrFun (congrArg (T.comp S.subtype) (b.sum_repr (ρ y))) x
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at ha
  rw [show f (x*y) = (T.comp S.subtype (ρ y)) x from rfl,← ha]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end FiniteFunction
end OscillatorChoice.Rallis.Tube

end BMSZ.Theory.GoodIntegral

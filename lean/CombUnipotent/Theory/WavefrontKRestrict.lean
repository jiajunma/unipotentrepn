import CombUnipotent.Theory.WavefrontKLeft

/-! # Changing compact variables with the same quotient density -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

namespace CompactPatch
variable (p : CompactPatch C P c) (k : C.compactGroup) {A : Set (Submodule ℂ V)}

def slice (A : Set (Submodule ℂ V)) : Set (realRadical C P) :=
  {z | z ∈ p.domain ∧ flagOf P (k * p.rep z) ∈ A}

theorem open_slice (h : IsOpen A) : IsOpen (p.slice k A) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have h₁ := ((p.differential z hz.1).left k).continuous
  have h₂ : ContinuousAt (fun x ↦ flagOf P (k * p.rep x)) z :=
    (compact_flag_continuous C P).continuousAt.comp h₁
  exact inter_mem (p.open_domain.mem_nhds hz.1) (h₂ (h.mem_nhds hz.2))

theorem quotient_slice (h : IsOpen A)
    (e : ∀ g : C.compactGroup, flagOf P (k*g) ∈ A → flagOf P g ∈ p.region)
    (I : C.compactGroup → ℝ≥0∞) (hI : Measurable I)
    (hi : ∀ a b, flagOf P a = flagOf P b → I a = I b) :
    (∫⁻ g in {g | flagOf P g ∈ A}, I g ∂compactHaar C) =
      ∫⁻ z in p.slice k A, I (k * p.rep z) * ENNReal.ofReal (c * (p.velocity z).jacobian)
        ∂radicalLebesgue C P := by
  have hf : Continuous (flagOf (C := C) P) := compact_flag_continuous C P
  have hA : MeasurableSet {g : C.compactGroup | flagOf P g ∈ A} := (h.preimage hf).measurableSet
  let J := Set.indicator {g : C.compactGroup | flagOf P g ∈ A} I
  have hJ : Measurable (fun g ↦ J (k*g)) :=
    (hI.indicator hA).comp (measurable_const.mul measurable_id)
  have ji (a b : C.compactGroup) (hab : flagOf P a = flagOf P b) : J (k*a) = J (k*b) := by
    have ht := (flagOf_mul_iff k a b).mpr hab
    simp only [J,Set.indicator,Set.mem_ofPred_eq,ht,hi _ _ ht]
  rw [← lintegral_indicator hA]
  change (∫⁻ g, J g ∂compactHaar C) = _
  rw [← lintegral_mul_left_eq_self J k]
  have hB : MeasurableSet {g : C.compactGroup | flagOf P g ∈ p.region} :=
    (p.open_region.preimage hf).measurableSet
  refine Eq.trans ?_ ((p.quotient _ hJ ji).trans ?_)
  · rw [← lintegral_indicator hB]
    apply lintegral_congr
    intro g
    by_cases hg : flagOf P (k*g) ∈ A
    · rw [Set.indicator_of_mem (show g ∈ {t | flagOf P t ∈ p.region} from e g hg)]
    · simp [J,Set.indicator,hg]
  · rw [← lintegral_indicator p.open_domain.measurableSet,
      ← lintegral_indicator (p.open_slice k h).measurableSet]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ p.domain
    · by_cases ht : flagOf P (k * p.rep z) ∈ A <;> simp [slice,J,Set.indicator,hz,ht]
    · simp [slice,Set.indicator,hz]

end CompactPatch
end BMSZ.Theory.WavefrontRow.Incidence.Germs

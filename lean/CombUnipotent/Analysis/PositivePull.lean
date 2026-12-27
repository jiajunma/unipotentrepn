import CombUnipotent.Analysis.PositiveAuxiliary

/-! # Pulling the original matrix integral to the compact extension -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  {dg : Measure G} {dh : Measure H}

theorem Positive.ClassicalRoots.Cover.liftHaar [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [BorelSpace G] [BorelSpace H] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space H]
    (p : Positive.ClassicalRoots.Cover H G) (dg : Measure G) [dg.IsHaarMeasure] :
    ∃ dh : Measure H, dh.IsHaarMeasure ∧ MeasurePreserving p.proj dh dg := by
  have := p.local_compact
  let ν : Measure H := haar
  have := p.push ν
  let r := haarScalarFactor dg (ν.map p.proj)
  have hr : 0 < r := haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨r • ν,?_,p.cont.measurable,?_⟩
  · exact IsHaarMeasure.smul ν (c := (r : ℝ≥0∞)) (by positivity) ENNReal.coe_ne_top
  · rw [Measure.map_smul _ p.cont.measurable.aemeasurable]
    exact (isMulLeftInvariant_eq_smul _ _).symm

namespace MatrixIntegral
variable {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {P : Seminorm ℂ (CompletedTensor E F)} {Q : Seminorm ℂ (CompletedTensor U V)}
  {d : ℝ} (I : MatrixIntegral dg A B P Q d) {p : H → G} (hp : MeasurePreserving p dh dg)

def pull (I : MatrixIntegral dg A B P Q d) (hp : MeasurePreserving p dh dg) :
    MatrixIntegral dh (A ∘ p) (B ∘ p) P Q d where
  integrand h := I.integrand (p h)
  pure h := I.pure (p h)
  cont h := I.cont (p h)
  absolute x y := (hp.integrable_comp (I.absolute x y).1).mpr (I.absolute x y)
  bound x y := by
    have he := integral_map hp.measurable.aemeasurable
      (f := fun g ↦ ‖I.integrand g x y‖) (by rw [hp.map_eq]; exact (I.absolute x y).norm.1)
    rw [hp.map_eq] at he
    exact he.symm.trans_le (I.bound x y)
  left := I.left
  right := I.right

theorem pull_form : (I.pull hp).form = I.form := by
  ext x y
  have he := integral_map hp.measurable.aemeasurable
    (f := fun g ↦ I.integrand g x y) (by rw [hp.map_eq]; exact (I.absolute x y).1)
  rw [hp.map_eq] at he
  exact he.symm

end MatrixIntegral
end BMSZ.Analysis

import CombUnipotent.Analysis.NativeRallisReductiveData
import CombUnipotent.Analysis.NativeRallisReductiveOperators
import CombUnipotent.Howe.ScaleParts

/-! # Transport the infinitesimal action by the Cartan chart -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep QuotientDual StarExact.Decay
open Symplectic.RadialGrowth Compact MeasureTheory Filter Topology
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}

def lieAction (c : Frame V n) (D : Fin n → E →L[ℂ] E) : c.lie →ₗ[ℝ] Module.End ℂ E where
  toFun X := (derived D (c.a.equivFun X)).toLinearMap
  map_add' X Y := by
    ext x
    simp [derived, add_smul, Finset.sum_add_distrib]
  map_smul' a X := by
    ext x
    simp [derived, Finset.smul_sum, mul_smul]

theorem lie_apply (X : c.lie) (x : E) :
    lieAction c D X x = derived D (c.a.equivFun X) x := rfl

theorem lie_axis (i : Fin n) : lieAction c D (c.a i) = (D i).toLinearMap := by
  ext x
  rw [lie_apply,Model.basis_vector,derived_axis]
  rfl

theorem lie_continuous (X : c.lie) : Continuous (lieAction c D X) :=
  (derived D _).continuous

theorem covariance [FiniteDimensional ℝ R] [IsTopologicalGroup G] [SeparatingDual ℂ E]
    (hs : ∀ x, Continuous fun g ↦ π g x)
    (hd : ∀ i, Generates π (M.chart.d i) (D i)) (g : G) (X : c.lie) :
    lieAction c D (M.realAd g X) * (π g).toLinearMap =
      (π g).toLinearMap * lieAction c D X := by
  ext x
  change derived D _ (π g x) = π g (derived D (c.a.equivFun X) x)
  rw [M.coordinates_ad,M.chart.covariance hs hd]

end BMSZ.Analysis.OpenCell.Reductive

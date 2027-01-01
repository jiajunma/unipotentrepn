import CombUnipotent.LeviExtension.InducedCThreeModulus
import CombUnipotent.LeviExtension.InducedInverseModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The chosen Levi operators cancel on all actual section values. -/
theorem invertedSection_cancel (S : Sections D X Y) (y : Y.V) (a : G) (q : Q) : X.act (S.levi q) (X.act (S.levi q⁻¹) (invertedSection S y a)) = invertedSection S y a := by
  have houter := S.covariance q ((↑(q⁻¹) : G) * a⁻¹) y
  have hinner := S.covariance q⁻¹ a⁻¹ y
  rw [hinner] at houter
  simp only [map_smul, smul_smul, modulus_inverse_product D q, one_smul] at houter
  have harg : (q : G) * ((↑(q⁻¹) : G) * a⁻¹) = a⁻¹ := by
    simp [← mul_assoc]
  rw [harg] at houter
  simpa only [invertedSection] using houter.symm

end BMSZ.Theory.LeviExtension

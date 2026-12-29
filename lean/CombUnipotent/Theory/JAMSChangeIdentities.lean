import CombUnipotent.Theory.JAMSCoordinateChange

/-! # Matrix and Gram identities for changes of adapted bases -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit

theorem change_identity {s : Signature} (b c : BasisAt s)  :
    changeMatrix b c * changeMatrix c b = 1 := by
  unfold changeMatrix
  rw [← LinearMap.toMatrix'_comp]
  have hcomp : (coordinateChange b c).comp (coordinateChange c b) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change b.symm (c (c.symm (b x))) = x
    simp
  rw [hcomp, LinearMap.toMatrix'_id]

theorem change_mulVec {s : Signature} (b c : BasisAt s) (x : Fin s.dim → ℂ) :
    changeMatrix b c *ᵥ x = b.symm (c x) := by
  change (LinearMap.toMatrix' (coordinateChange b c)) *ᵥ x = (coordinateChange b c) x
  exact LinearMap.toMatrix'_mulVec (coordinateChange b c) x

theorem adapted_gram_iff {s : Signature} (b : BasisAt s)  :
    Adapted b ↔ (gramAt b).toMatrix' = (family s.kind).gram s.dim := by
  constructor
  · intro hb
    apply Matrix.ext
    intro i j
    rw [LinearMap.BilinForm.toMatrix'_apply]
    exact hb i j
  · intro h i j
    have h' := congrArg (fun A : Mat s.dim => A i j) h
    rw [LinearMap.BilinForm.toMatrix'_apply] at h'
    exact h'

theorem gramAt_change {s : Signature} (b c : BasisAt s)  :
    (gramAt c).toMatrix' = (changeMatrix b c)ᵀ * (gramAt b).toMatrix' * changeMatrix b c := by
  unfold changeMatrix
  rw [← LinearMap.BilinForm.toMatrix'_comp]
  apply Matrix.ext
  intro i j
  simp only [LinearMap.BilinForm.toMatrix'_apply]
  unfold gramAt coordinateChange
  change (standardGroup s).space.B (c (Pi.single i 1)) (c (Pi.single j 1)) =
    (standardGroup s).space.B
      (b (b.symm (c (Pi.single i 1))))
      (b (b.symm (c (Pi.single j 1))))
  simp only [b.apply_symm_apply]

theorem columnOperator_change {s : Signature} (b c : BasisAt s) (a : Module.End ℂ (standardGroup
    s).V) :
    columnOperator c a = (coordinateChange c b).comp ((columnOperator b a).comp
      (coordinateChange b c)) := by
  apply LinearMap.ext
  intro x
  change c.symm (a (c x)) = c.symm (b (b.symm (a (b (b.symm (c x))))))
  simp

theorem classicalMatrix_columns {s : Signature} (b : BasisAt s) (g : (standardGroup s).G) :
    classicalMatrix b g = LinearMap.toMatrix' (columnOperator b ((standardGroup
      s).native.defining.data.rep g).val.toLinearMap) := by
  ext i j
  rfl

end BMSZ.Theory.Paper.JAMS.Family

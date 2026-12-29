import CombUnipotent.Theory.JAMSGroupStar

/-! # The finite model for the actual matrix generators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped ComplexOrder TensorProduct InnerProductSpace

theorem represented_generator {f : Family} {n : ℕ} (x : f.Lie n) :
    represented starIsometry (ι ℂ x) := by
  let P := AdjointSpace.lieModel f n
  let M : FullModel f n starIsometry :=
    { V := P.V
      d := fun g ↦ (onLie g).toLinearMap
      q := (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n).toLinearMap
      adj := by
        intro g y z
        let Y : f.Lie n := y
        let Z : f.Lie n := z
        change (Z.val * (1 : Mat n) * (g.val.val * Y.val * g.val.inv)ᴴ).trace =
          ((g.val.valᴴ * Z.val * g.val.invᴴ) * (1 : Mat n) * Y.valᴴ).trace
        simpa only [mul_one] using
          (trace_conjugation_adjoint g.val.val g.val.inv Y.val Z.val)
      equiv := fun g v ↦ (fullAction_gen g v).symm }
  exact ⟨M, x, rfl⟩

theorem starIsometry_involutive (f : Family) (n : ℕ) :
    Function.Involutive (starIsometry (f := f) (n := n)) := by
  intro g
  apply Subtype.ext
  apply Units.ext
  exact Matrix.conjTranspose_conjTranspose g.val.val

theorem fullAction_star_gen {f : Family} {n : ℕ} (g : f.fullGroup n) (x : f.Lie n) :
    f.fullAction n (starIsometry g) (ι ℂ x) = ι ℂ (AdjointSpace.dagger (onLie g⁻¹
      (AdjointSpace.dagger x))) := by
  rw [fullAction_gen]
  refine congrArg (fun y : f.Lie n => ι ℂ y) ?_
  apply Subtype.ext
  simp [onLie, AdjointSpace.dagger, starIsometry, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end BMSZ.Theory.Paper.JAMS.Family

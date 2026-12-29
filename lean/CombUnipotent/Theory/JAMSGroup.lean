import CombUnipotent.Theory.JAMSIsometries

/-! # Conjugation by the full complex matrix group in JAMS (2.1) -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The entire complex isometry group. In particular no determinant condition
is imposed for the even orthogonal algebra. -/
def fullGroup (f : Family) (n : ℕ) : Subgroup (Mat n)ˣ where
  carrier := {g | g.valᵀ * f.gram n * g.val = f.gram n}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh ↦ isometry_mul g hg h hh
  inv_mem' := fun {g} hg ↦ isometry_inv g hg

variable {f : Family} {n : ℕ}

/-- Conjugation preserves the actual skew-adjoint Lie algebra. -/
def onLie (g : f.fullGroup n) : f.Lie n →ₗ⁅ℂ⁆ f.Lie n where
  toFun x := ⟨g.val.val * x.val * g.val.inv, skew_conjugate g.val g.property x⟩
  map_add' x y := by
    apply Subtype.ext
    change g.val.val * (x.val + y.val) * g.val.inv = _
    rw [mul_add, add_mul]
    rfl
  map_smul' r x := by
    apply Subtype.ext
    change g.val.val * (r • x.val) * g.val.inv = _
    rw [mul_smul_comm, smul_mul_assoc]
    rfl
  map_lie' {x y} := Subtype.ext (skew_conjugate_lie g.val x y)

/-- The lift is specified on every Lie generator. -/
def liftAction (g : f.fullGroup n) : f.U n →ₐ[ℂ] f.U n :=
  UniversalEnvelopingAlgebra.lift ℂ ((ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n).comp (onLie g))

end BMSZ.Theory.Paper.JAMS.Family

import CombUnipotent.AC.HomSigns

/-! # The two block general linear actions -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Bool}
  {A B : Matrix ι ι ℂ}

/-- Matrix entries between axes of different signs vanish. -/
def Respects (s : ι → Bool) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j, s i ≠ s j → A i j = 0

omit [Fintype ι] in
theorem respects_id (s : ι → Bool) : Respects s 1 := by
  intro i j h
  exact Matrix.one_apply_ne (fun he ↦ h (congrArg s he))

omit [Fintype ι] [DecidableEq ι] in
theorem Respects.transposed (ha : Respects s A) : Respects s Aᵀ := by
  intro i j h
  exact ha j i (Ne.symm h)

omit [DecidableEq ι] in
theorem Respects.product (ha : Respects s A) (hb : Respects s B) :
    Respects s (A * B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : s i = s k
  · rw [hb k j (e ▸ h),mul_zero]
  rw [ha i k e,zero_mul]

/-- The matrix quotient of the compact complexification in the signature axes. -/
def blocks (s : ι → Bool) : Subgroup (Matrix ι ι ℂ)ˣ where
  carrier := {g | Respects s g.val ∧ Respects s (g⁻¹).val}
  one_mem' := by simpa only [Set.mem_ofPred_eq,inv_one,Units.val_one,and_self] using respects_id s
  mul_mem' {x y} hx hy := by
    change Respects s (x * y).val ∧ Respects s ((x * y)⁻¹).val
    rw [_root_.mul_inv_rev]
    exact ⟨hx.1.product hy.1,hy.2.product hx.2⟩
  inv_mem' {x} hx := by
    change Respects s (x⁻¹).val ∧ Respects s ((x⁻¹)⁻¹).val
    rw [inv_inv]
    exact ⟨hx.2,hx.1⟩

def direct (s : ι → Bool) : blocks s →* Matrix ι ι ℂ where
  toFun g := g.val.val
  map_one' := rfl
  map_mul' _ _ := rfl

def contragredient (s : ι → Bool) : blocks s →* Matrix ι ι ℂ where
  toFun g := (direct s g⁻¹)ᵀ
  map_one' := by rw [inv_one,map_one,Matrix.transpose_one]
  map_mul' x y := by rw [_root_.mul_inv_rev,map_mul,Matrix.transpose_mul]

theorem direct_blocks (g : blocks s) : Respects s (direct s g) := g.property.1

theorem dual_blocks (g : blocks s) : Respects s (contragredient s g) :=
  (direct_blocks g⁻¹).transposed

theorem dual_pair (g : blocks s) : direct s g * (contragredient s g)ᵀ = 1 := by
  change direct s g * ((direct s g⁻¹)ᵀ)ᵀ = 1
  rw [Matrix.transpose_transpose,← map_mul,mul_inv_cancel,map_one]

theorem pair_dual (g : blocks s) : (direct s g)ᵀ * contragredient s g = 1 := by
  change (direct s g)ᵀ * (direct s g⁻¹)ᵀ = 1
  rw [← Matrix.transpose_mul,← map_mul,inv_mul_cancel,map_one,Matrix.transpose_one]

end BMSZ.AC.TypeA.HomCompact

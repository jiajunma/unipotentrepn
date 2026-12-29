import CombUnipotent.CountingProof.ReplaceClassical
import CombUnipotent.CountingProof.StandardAction

/-! # The trivial line in the type B replacement

The extra negative direction in (6.19) survives as a pointwise fixed
line for the even orthogonal group. This also works when the new block
has dimension zero and the original block consists of the line alone.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis Module

abbrev Line := (RowModel.model .B (0, 1)).V

def negativeLine : ClassicalData .B Line := model .B (0, 1)

theorem negative_indices : negativeLine.form.indices ⊤ = (0, 1) :=
  model_indices (by simp [RowOK, oddFree, quaternionic])

theorem line_dimension : finrank ℂ Line = 1 := by
  rw [← negativeLine.dimension, negative_indices]
  rfl

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] {k : ℕ}

/-- The original bad block is the oriented sum of the modified block and
a line of signature (0,1). The modified group acts through the first factor. -/
theorem typeB_line (B : ClassicalData .B U) (Y : ClassicalData .B V)
    (hb : B.form.indices ⊤ = (k, k)) (hy : Y.form.indices ⊤ = (k, k+1)) :
    ∃ (he : Even (finrank ℂ U)) (e : (U × Line) ≃ₗ[ℂ] V), (B.product negativeLine he).Preserves Y e ∧
      ∃ ρ : B.group →* Y.group, Function.Injective ρ ∧
        (∀ (g : B.group) (x : U) (y : Line), (ρ g).val (e (x, y)) = e (g.val x, y)) ∧
        ∀ (g : B.group) (y : Line), (ρ g).val (e (0, y)) = e (0, y) := by
  have he : Even (finrank ℂ U) := by
    rw [← B.dimension, hb]
    exact ⟨k, rfl⟩
  have hm : ∃ e, (B.product negativeLine he).Preserves Y e := by
    rw [ClassicalData.classify]
    change (B.toFormSpace.product negativeLine.toFormSpace).form.indices ⊤ = _
    rw [FormSpace.product_indices, hb, negative_indices, hy]
    rfl
  obtain ⟨e, h⟩ := hm
  let f := blockHom e (ClassicalData.blocks h)
  let ρ := f.comp (MonoidHom.inl B.group negativeLine.group)
  have ha (g : B.group) (x : U) (y : Line) : (ρ g).val (e (x, y)) = e (g.val x, y) :=
    blockHom_apply (ClassicalData.blocks h) g 1 x y
  refine ⟨he, e, h, ρ, ?_, ha, ?_⟩
  · intro g k heq
    exact congrArg Prod.fst (blockHom_injective (ClassicalData.blocks h) heq)
  · intro g y
    rw [ha, map_zero]

end BMSZ.Counting.Standard

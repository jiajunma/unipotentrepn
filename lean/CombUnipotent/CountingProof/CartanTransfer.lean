import CombUnipotent.CountingProof.CartanCorrection

/-! # Transfer a diagonal operator to a basis of specified Gram matrix

A form with entries supported on opposite weights makes the
operator skew. Correcting the basis then preserves each weight.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup

open Module BMSZ.Orbit LinearMap

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- Skew-adjointness follows from the weight condition on nonzero entries. -/
theorem skew_of_entries (B : LinearMap.BilinForm ℂ V) (H : Module.End ℂ V)
    (b : Basis ι ℂ V) (w : ι → ℂ) (hw : ∀ i, H (b i) = w i • b i)
    (hz : ∀ i j, B (b i) (b j) ≠ 0 → w j = -w i) :
    ∀ x y, B (H x) y = - B x (H y) := by
  have h : LinearMap.comp B H = - LinearMap.flip (LinearMap.comp B.flip H) := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change B (H (b i)) (b j) = - B (b i) (H (b j))
    rw [hw i, hw j, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
      smul_eq_mul]
    by_cases hij : B (b i) (b j) = 0
    · simp [hij]
    · rw [hz i j hij, neg_mul, neg_neg]
  intro x y
  exact congrArg (fun F : LinearMap.BilinForm ℂ V ↦ F x y) h

/-- Transport the diagonalizing basis along an isometry commuting with H. -/
theorem transfer_diagonal [FiniteDimensional ℂ V] (C : ClassicalSpace V)
    (H : Module.End ℂ V) (hc : ∀ x y, C.B (H x) y = - C.B x (H y))
    (B : LinearMap.BilinForm ℂ V) (hb : B.Nondegenerate) (hs : ∀ x y, B y x = C.ε * B x y)
    (b : Basis ι ℂ V) (w : ι → ℂ) (hw : ∀ i, H (b i) = w i • b i)
    (hz : ∀ i j, B (b i) (b j) ≠ 0 → w j = -w i) :
    ∃ a : Basis ι ℂ V, (∀ i, H (a i) = w i • a i) ∧ ∀ i j, C.B (a i) (a j) = B (b i) (b j) := by
  obtain ⟨e, he, hcomm⟩ := form_isometry_commuting (C := C) hb hs hc
    (skew_of_entries B H b w hw hz)
  refine ⟨b.map e, ?_, ?_⟩
  · intro i
    rw [Basis.map_apply, hcomm, hw, map_smul]
  · intro i j
    rw [Basis.map_apply, Basis.map_apply, he]

end BMSZ.Counting.DualGroup

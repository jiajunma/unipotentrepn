import CombUnipotent.Orbit.Orientation

/-! # The quaternionic orientation of Counting (6.5) -/

noncomputable section

namespace BMSZ.Orbit.Orientation
open Module Matrix ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {n : ℕ} {u : Fin n → V}

/-- A J-paired, B-orthonormal frame before multiplying by i. -/
structure Paired (C : ClassicalSpace V) (u : Fin n → V) : Prop where
  orth : ∀ i j, C.B (u i) (u j) = if i = j then 1 else 0
  cross : ∀ i j, C.B (u i) (C.J (u j)) = 0

def axes (n : ℕ) (i : Fin n) : Coord n × Coord n := (Pi.single i 1,0)

theorem axes_paired (n : ℕ) : Paired (quaternionicOrthogonal n) (axes n) := by
  constructor
  · intro i j
    change (Pi.single i 1 : Coord n) ⬝ᵥ Pi.single j 1 + (0 : Coord n) ⬝ᵥ 0 = _
    simp [Pi.single_apply,eq_comm]
  · intro i j
    change (Pi.single i 1 : Coord n) ⬝ᵥ star (0 : Coord n) +
      (0 : Coord n) ⬝ᵥ (-star (Pi.single j 1 : Coord n)) = _
    simp

theorem Paired.exists_of_dim [FiniteDimensional ℂ V] (he : C.ε = 1)
    (hd : C.d = -1) (hn : finrank ℂ V = 2*n) :
    ∃ u : Fin n → V, Paired C u := by
  have hz : (quaternionicOrthogonal n).gradingSignature = C.gradingSignature := by
    rw [quaternionicOrthogonal_signature]
    have hr := C.gradingSignature_sum
    have hk := C.gradingSignature_eq_of_d_neg hd
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  obtain ⟨f,hf⟩ := (cartan_classification (C := quaternionicOrthogonal n) (D := C)
    he.symm hd.symm).mpr hz
  refine ⟨f ∘ axes n,fun i j ↦ ?_,fun i j ↦ ?_⟩
  · rw [Function.comp_apply,Function.comp_apply,hf.form]; exact (axes_paired n).orth i j
  · rw [Function.comp_apply,Function.comp_apply,hf.real,hf.form]; exact (axes_paired n).cross i j

def pairedVectors (C : ClassicalSpace V) (u : Fin n → V) :
    Fin n ⊕ Fin n → V := Sum.elim (fun i ↦ Complex.I • u i) (fun i ↦ C.J (u i))

def gram {ι : Type*} (C : ClassicalSpace V) (v : ι → V) : Matrix ι ι ℂ :=
  .of fun i j ↦ C.B (v i) (v j)

theorem Paired.gram_eq (h : Paired C u) :
    gram C (pairedVectors C u) = fromBlocks (-(1 : Square n)) 0 0 (1 : Square n) := by
  ext (i|i) (j|j)
  · simp [gram,pairedVectors,h.orth,Square,Matrix.one_apply,Complex.I_mul_I]; split <;> simp
  · simp [gram,pairedVectors,h.cross]
  · have he : C.B (C.J (u i)) (u j) = 0 := by rw [C.B_swap,h.cross,mul_zero]
    simp [gram,pairedVectors,he]
  · simp [gram,pairedVectors,C.B_J,h.orth,Square,Matrix.one_apply]

/-- The interleaving of the 2n vectors does not affect their self-pairing. -/
theorem Paired.det (h : Paired C u) (e : Fin (2*n) ≃ (Fin n ⊕ Fin n)) :
    (gram C (pairedVectors C u ∘ e)).det = (-1)^n := by
  change ((gram C (pairedVectors C u)).submatrix e e).det = _
  rw [det_submatrix_equiv_self,h.gram_eq,det_fromBlocks_zero₂₁,det_neg,det_one,Fintype.card_fin]
  simp

theorem Paired.normalized (h : Paired C u) (e : Fin (2*n) ≃ (Fin n ⊕ Fin n)) :
    top (gram C (pairedVectors C u ∘ e)) = 1 := quaternionic_unit (h.det e)

end BMSZ.Orbit.Orientation

import CombUnipotent.Cartans.RealMatrixDistinct

/-! # Transport of a complete diagonal torus by a change of paired weight basis -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines FormData
variable {I K : Type}

/-- Reciprocal and real diagonal entries. In special odd dimension
the entry on the unpaired axis must be one. -/
def spectrum (D : FormData I) : Set (I → ℂ) := {z |
  (∀ i, z i * z (D.partner i) = 1) ∧
  (∀ i, z (D.real i) = conj (z i)) ∧
  ∀ i, D.partner i = i → z i = 1}

theorem spectrum_even (t s r : ℕ) (A : Type) :
    spectrum (paired t s r A) = torus t s r A := by
  ext z
  change _ ∧ _ ∧ _ ↔ Torus z
  refine ⟨fun h ↦ ⟨h.1,h.2.1⟩,fun h ↦ ⟨h.1,h.2,?_⟩⟩
  rintro ⟨i,b⟩ hi
  change Paired.swap _ (i,b) = (i,b) at hi
  cases b <;> simp at hi

theorem spectrum_odd (t s r : ℕ) (A : Type) (pos : Bool) :
    spectrum (odd t s r A pos) = augmented t s r A := by
  ext z
  constructor
  · intro h
    refine ⟨fun i ↦ z (inl i),⟨fun i ↦ h.1 (inl i),fun i ↦ h.2.1 (inl i)⟩,?_⟩
    funext i
    rcases i with i|i
    · rfl
    · exact h.2.2 (inr i) rfl
  · rintro ⟨u,hu,rfl⟩
    have hv : u ∈ spectrum (paired t s r A) := by rw [spectrum_even]; exact hu
    refine ⟨?_,?_,?_⟩
    · rintro (i|i)
      · exact hu.1 i
      · exact one_mul _
    · rintro (i|i)
      · exact hu.2 i
      · exact (map_one _).symm
    · rintro (i|i) h
      · exact hv.2.2 i (inl.inj h)
      · rfl

/-- A reindexing of weight lines with a scalar at each new basis vector. -/
structure Coordinates (D : FormData I) (E : FormData K) where
  index : K ≃ I
  real : ∀ k, index (E.real k) = D.real (index k)
  partner : ∀ k, index (E.partner k) = D.partner (index k)
  c : K → ℂ
  gram : ∀ k, E.b k * c k * c (E.partner k) = D.b (index k)
  real_coeff : ∀ k, E.j k * conj (c (E.real k)) = c k * D.j (index k)

namespace Coordinates
variable {D : FormData I} {E : FormData K} (C : Coordinates D E)

theorem nonzero (i : K) : C.c i ≠ 0 := by
  intro h
  have hc := C.gram i
  rw [h,mul_zero,zero_mul] at hc
  exact left_ne_zero_of_mul_eq_one (D.b_sq _) hc.symm

def linear : Vec I ≃ₗ[ℂ] Vec K where
  toFun x i := C.c i * x (C.index i)
  invFun y i := (C.c (C.index.symm i))⁻¹ * y (C.index.symm i)
  left_inv x := by funext i; simp [C.nonzero]
  right_inv y := by funext i; simp [C.nonzero]
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; simp [mul_left_comm]

theorem linear_apply (x : Vec I) (i : K) : C.linear x i = C.c i * x (C.index i) := rfl

theorem transport (z : Vec I) : z ∘ C.index ∈ spectrum E ↔ z ∈ spectrum D := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨k,rfl⟩ := C.index.surjective i
      rw [← C.partner]
      exact h.1 k
    · intro i
      obtain ⟨k,rfl⟩ := C.index.surjective i
      rw [← C.real]
      exact h.2.1 k
    · intro i hi
      obtain ⟨k,rfl⟩ := C.index.surjective i
      exact h.2.2 k (C.index.injective ((C.partner k).trans hi))
  · intro h
    exact ⟨fun i ↦ by simp only [Function.comp_apply,C.partner,h.1 _],
      fun i ↦ by simp only [Function.comp_apply,C.real,h.2.1 _],
      fun i hi ↦ h.2.2 _ (by rw [← C.partner,hi])⟩

theorem torus_action : across C.linear (spectrum D) (spectrum E) := by
  have he (z x : Vec I) : C.linear (scales z x) = scales (z ∘ C.index) (C.linear x) := by
    funext i
    simp [linear_apply,scales,mul_assoc]
  refine ⟨fun z hz ↦ ⟨_,(C.transport z).mpr hz,he z⟩,?_⟩
  intro w hw
  let z := w ∘ C.index.symm
  have h : z ∘ C.index = w := by ext; simp [z]
  exact ⟨z,(C.transport z).mp (by rw [h]; exact hw),by rw [← h]; exact he z⟩

theorem J (x : Vec I) : C.linear (D.J x) = E.J (C.linear x) := by
  funext i
  rw [linear_apply,J_apply,J_apply,linear_apply,map_mul,C.real,← mul_assoc (E.j i),C.real_coeff,mul_assoc]

variable [Fintype I] [Fintype K]

theorem B (x y : Vec I) : E.B (C.linear x) (C.linear y) = D.B x y := by
  rw [B_apply,B_apply,← Equiv.sum_comp C.index (fun i ↦ D.b i * x i * y (D.partner i))]
  apply sum_congr rfl
  intro k _
  rw [linear_apply,linear_apply,C.partner,← C.gram]
  ring

include C in
theorem isometry : conjugate D E (spectrum D) (spectrum E) :=
  ⟨C.linear,C.B,C.J,C.torus_action⟩

include C in
theorem signature : D.space.gradingSignature = E.space.gradingSignature := by
  apply ClassicalSpace.gradingSignature_eq_of_isometry _ _ C.linear
  intro x
  change ClassicalSpace.phase 1 * E.B (C.linear x) (E.J (C.linear x)) =
    ClassicalSpace.phase 1 * D.B x (D.J x)
  rw [← C.J,C.B]

end Coordinates

end BMSZ.Counting.RealMatrix.Change

import CombUnipotent.Cartans.RealMatrixSpSpace
import CombUnipotent.Orbit.FormClassification

/-! # Characterization of Cartan isometries in terms of J, K and the positive form -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Regular
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W} {D : Data I}

theorem recover (C : ClassicalSpace V) (x y : V) :
    C.B x (K C y) = C.d * C.h x y := by
  have hd : conj C.d = C.d := by
    rcases mul_self_eq_one_iff.mp C.d_sq with h|h <;> simp [h]
  rw [← C.B_L,K,← C.comm,C.L_sq,map_smulₛₗ,hd,LinearMap.BilinForm.smul_right]
  rfl

theorem K_surjective (C : ClassicalSpace V) : Function.Surjective (K C) := by
  intro x
  refine ⟨K C (C.ε • x),?_⟩
  rw [K_sq,smul_smul,C.ε_sq,one_smul]

theorem carries_B (hd : C.d = E.d) (f : V ≃ₗ[ℂ] W)
    (hk : ∀ x, f (K C x) = K E (f x)) (hh : ∀ x y, E.h (f x) (f y) = C.h x y)
    (x y : V) : E.B (f x) (f y) = C.B x y := by
  obtain ⟨v,rfl⟩ := K_surjective C y
  rw [hk,recover,recover,hd,hh]

theorem isometry_iff [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (he : C.ε = E.ε) (hd : C.d = E.d) :
    Nonempty (Isometry C E) ↔ C.gradingSignature = E.gradingSignature := by
  rw [← BMSZ.Orbit.cartan_classification he hd]
  exact ⟨fun ⟨P⟩ ↦ ⟨P.map,⟨he,hd,P.B,fun x ↦ (P.J x).symm⟩,fun x ↦ (P.L x).symm⟩,
    fun ⟨f,h⟩ ↦ ⟨f,h.form,fun x ↦ (h.real x).symm,h.metric⟩⟩

structure Frame (C : ClassicalSpace V) (D : Data I) [DecidableEq I] where
  b : Basis I ℂ V
  he : C.ε = D.ε
  hd : C.d = D.d
  h : ∀ i j, C.h (b i) (b j) = if i = j then 1 else 0
  J : ∀ i, C.J (b i) = D.j i • b (D.bar i)
  K : ∀ i, Regular.K C (b i) = D.k i • b (D.pair i)

end BMSZ.Counting.RealMatrix.Standard

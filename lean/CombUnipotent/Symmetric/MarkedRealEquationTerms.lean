import CombUnipotent.Symmetric.MarkedFieldCoefficient
import CombUnipotent.Symmetric.MarkedVelocityEquations
import CombUnipotent.Symmetric.MarkedSignatureSubgroup

/-! # Real and quaternionic derivatives and the Hermitian equations -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Continuation.AV
open BMSZ.Counting.Standard BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.UnitaryFock Covariant Covariant.Signature
open scoped ComplexConjugate LieGroup Manifold ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

theorem complex_differential_conj {A : SmoothGroup} (X : A.lie) (f : A.G → ℂ) (w : ℂ)
    (h : A.Differential X f w) :
    A.Differential X (fun a ↦ conj (f a)) (conj w) := by
  obtain ⟨u, v, hu, hv⟩ := h
  refine ⟨u, -v, ?_, ?_⟩
  · intro a
    change conj (f a) = (u a : ℂ) + Complex.I * (↑(-(v a)) : ℂ)
    rw [hu a]
    simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, mul_neg]
  · rw [hv, map_neg X]
    simp

theorem differential_form_product {A : SmoothGroup} (X : A.lie) {V : Type} [AddCommGroup V]
    [Module ℂ V]
    (g : A.G →* V ≃ₗ[ℂ] V) (T : End ℂ V)
    (Q : Orbit.Hermitian V) (u v w : V) (L : Dual ℂ V)
    (h₁ : A.Differential X (fun a ↦ L (g a v)) (L (T v)))
    (h₂ : A.Differential X (fun a ↦ Q.B u (g a w)) (Q.B u (T w))) :
    A.Differential X (fun a ↦ L (g a v) * Q.B u (g a w))
      (L (T v) * Q.B u w + L v * Q.B u (T w)) := by
  have h1 (z : V) : (1 : V ≃ₗ[ℂ] V) z = z := rfl
  simpa only [map_one, h1] using complex_differential_mul X h₁ h₂

end BMSZ.Counting.Symmetric.Marked.Cartan

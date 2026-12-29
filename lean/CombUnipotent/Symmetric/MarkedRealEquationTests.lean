import CombUnipotent.Symmetric.MarkedFieldCoefficient
import CombUnipotent.Symmetric.MarkedVelocityEquations
import CombUnipotent.Symmetric.MarkedSignatureSubgroup

/-! # Conjugate coefficients and the terms of the differentiated Hermitian form -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Continuation.AV
open BMSZ.Counting.Standard BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.UnitaryFock Covariant Covariant.Signature
open scoped ComplexConjugate LieGroup Manifold ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

theorem semilinear_conjugate_dual {V : Type} [AddCommGroup V] [Module ℂ V] (J : V →ₗ⋆[ℂ] V)
    (L : Dual ℂ V) :
    ∃ P : Dual ℂ V, ∀ w, P w = conj (L (J w)) := by
  let P : Dual ℂ V :=
    { toFun := fun w ↦ conj (L (J w)),
      map_add' := by
        intros
        simp only [map_add],
      map_smul' := by
        intros
        simp only [map_smulₛₗ, map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply, RingHom.id_apply] }
  exact ⟨P, fun w ↦ rfl⟩

theorem differential_conjugate_equation {A : SmoothGroup} (X : A.lie) {V : Type} [AddCommGroup V]
    [Module ℂ V]
    (g : A.G →* V ≃ₗ[ℂ] V) (T : End ℂ V)
    (h : ∀ v (L : Dual ℂ V), A.Differential X (fun a ↦ L (g a v)) (L (T v)))

    (hc : ∀ (f : A.G → ℂ) (w : ℂ), A.Differential X f w → A.Differential X (fun a ↦ conj (f a)) (conj w))
    (J : V →ₗ⋆[ℂ] V) (hj : ∀ a v, J (g a v) = g a (J v)) (v : V) (L P : Dual ℂ V)
    (hP : ∀ w, P w = conj (L (J w))) :
    L (J (T v)) = L (T (J v)) := by
  have k := hc _ _ (h v P)
  simp only [hP, starRingEnd_self_apply, hj] at k
  exact complex_differential_unique k (h (J v) L)

theorem centralizer_equation {A : SmoothGroup} {V : Type} [AddCommGroup V] [Module ℂ V]
    (g : A.G →* V ≃ₗ[ℂ] V) {q : Bool} (Y : LinearData q V) (hg : ∀ a, g a ∈ Y.group) :
    ∀ a v, Y.J (g a v) = g a (Y.J v) := by
  intro a
  exact hg a

theorem differential_hermitian_right {A : SmoothGroup} (X : A.lie) {V : Type} [AddCommGroup V]
    [Module ℂ V]
    (g : A.G →* V ≃ₗ[ℂ] V) (T : End ℂ V)
    (h : ∀ v (L : Dual ℂ V), A.Differential X (fun a ↦ L (g a v)) (L (T v)))

    (hc : ∀ (f : A.G → ℂ) (w : ℂ), A.Differential X f w → A.Differential X (fun a ↦ conj (f a)) (conj w))
    (Q : Orbit.Hermitian V) (v w : V) :
    A.Differential X (fun a ↦ Q.B v (g a w)) (Q.B v (T w)) := by
  have k := hc _ _ (h w (Q.left v))
  change A.Differential X (fun a ↦ conj (Q.B (g a w) v)) (conj (Q.B (T w) v)) at k
  simpa only [Q.herm] using k

theorem differential_form_sum {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V)
    (Q : Orbit.Hermitian V) (T : End ℂ V) (v w : V) :
    (∑ i, (B.coord i (T v) * Q.B (B i) w + B.coord i v * Q.B (B i) (T w))) =
      Q.B (T v) w + Q.B v (T w) := by
  rw [Finset.sum_add_distrib, form_expansion B Q (T v) w,
    form_expansion B Q v (T w)]

theorem unitary_form_constant {A : SmoothGroup} (X : A.lie) {V : Type} [AddCommGroup V]
    [Module ℂ V]
    (g : A.G →* V ≃ₗ[ℂ] V) (T : End ℂ V)
    [FiniteDimensional ℂ V] (Y : UnitaryData V) (hg : ∀ a, g a ∈ Y.group)
    (v w : V)
    (hd : A.Differential X (fun a ↦ Y.form.B (g a v) (g a w))
      (Y.form.B (T v) w + Y.form.B v (T w))) :
    Y.form.B (T v) w + Y.form.B v (T w) = 0 := by
  have he (a : A.G) : Y.form.B (g a v) (g a w) = Y.form.B v w := hg a v w
  simp_rw [he] at hd
  exact complex_differential_unique hd (complex_differential_const X (Y.form.B v w))

theorem sheet_linear_preserves (g : GroupLabel) (a : group g) :
    Sheet.linear g a ∈ (signatureSpace g).group := by exact (UnitaryBlocks.action g a).property

end BMSZ.Counting.Symmetric.Marked.Cartan

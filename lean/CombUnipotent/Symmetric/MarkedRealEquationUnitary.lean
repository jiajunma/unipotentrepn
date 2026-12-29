import CombUnipotent.Symmetric.MarkedRealEquationLinear
import CombUnipotent.Symmetric.MarkedEntryTests

/-! # Differentiating the Hermitian equation for both unitary sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV Standard Standard.UnitaryBlocks
open BMSZ.UnitaryFock Covariant Covariant.Signature

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : SmoothGroup} (X : A.lie) {V : Type} [AddCommGroup V] [Module ℂ V]
  (g : A.G →* V ≃ₗ[ℂ] V) (T : End ℂ V)
  (h : ∀ v (L : Dual ℂ V), A.Differential X (fun a ↦ L (g a v)) (L (T v)))

include h in
theorem differential_hermitian {n : ℕ} (B : Basis (Fin n) ℂ V)
    (Q : BMSZ.Orbit.Hermitian V) (v w : V) :
    A.Differential X (fun a ↦ Q.B (g a v) (g a w))
      (Q.B (T v) w + Q.B v (T w)) := by
  have hd := complex_differential_sum X Finset.univ
    (fun i a ↦ B.coord i (g a v) * Q.B (B i) (g a w))
    (fun i ↦ B.coord i (T v) * Q.B (B i) w + B.coord i v * Q.B (B i) (T w))
    (fun i ↦ differential_form_product X g T Q (B i) v w (B.coord i) (h v (B.coord i))
      (differential_hermitian_right X g T h (complex_differential_conj X) Q (B i) w))
  simpa only [differential_form_sum, form_expansion] using hd

include h in
theorem unitary_differential_mem [FiniteDimensional ℂ V] (Y : UnitaryData V)
    (hg : ∀ a, g a ∈ Y.group) : T ∈ unitaryLie Y := by
  rw [mem_unitaryLie]
  exact fun v w ↦ unitary_form_constant X g T Y hg v w
    (differential_hermitian X g T h (Module.finBasis ℂ V) Y.form v w)

theorem sheet_differential_mem (s : GroupLabel) (r : A.G →* group s) (D : End ℂ (Axis s → ℂ))
    (hd : ∀ v (L : Dual ℂ (Axis s → ℂ)), A.Differential X
      (fun a ↦ L (Sheet.linear s (r a) v)) (L (D v))) :
    D ∈ unitaryLie (signatureSpace s) :=
  unitary_differential_mem X ((Sheet.linear s).comp r) D hd (signatureSpace s)
    (fun a ↦ sheet_linear_preserves s (r a))

end BMSZ.Counting.Symmetric.Marked.Cartan

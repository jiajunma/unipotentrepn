import CombUnipotent.Symmetric.MarkedTestCurveComparison
import CombUnipotent.Annihilator.Coherent

/-! # Coefficient derivatives of a representation of the complex group -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Continuation.Wall

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D}
  (S : RealSetting F) {p : ℂ → S.C.G} {X Y : S.C.lie}

theorem integrated_curve_derivative {U : Type} [AddCommGroup U] [Module ℂ U]
    (δ : Representation ℂ S.C.G U) (d : S.complex.L →ₗ[ℂ] End ℂ U)
    (hd : ∀ Z v (L : Dual ℂ U), S.C.Differential Z (fun g ↦ L (δ g v))
      (L (d (S.identify.map Z) v)))
    (h : ComplexTestCurve p X Y)
    (hi : S.identify.map Y = Complex.I • S.identify.map X) (v : U) (L : Dual ℂ U) :
    HasDerivAt (fun t : ℂ ↦ L (δ (p t) v)) (L (d (S.identify.map X) v)) 0 :=
  (coefficient_derivative_iff h (hd X v L) (hd Y v L) _).mpr
    ⟨rfl, imaginary_coefficient d L v _ _ hi⟩

theorem integrates_curve_derivative (M : Fibre D.U) (hM : Integrates S M) :
    ∃ (δ : Representation ℂ S.C.G M.V) (d : S.complex.L →ₗ[ℂ] End ℂ M.V),
      (∀ Z, d (S.identify.map (S.ι.diff Z)) = M.d (D.gen (F.j.map Z))) ∧
      ∀ (p : ℂ → S.C.G) (X Y : S.C.lie), ComplexTestCurve p X Y →
        S.identify.map Y = Complex.I • S.identify.map X →
        ∀ v (L : Dual ℂ M.V), HasDerivAt (fun t : ℂ ↦ L (δ (p t) v))
          (L (d (S.identify.map X) v)) 0 := by
  obtain ⟨δ, d, hd, hj⟩ := hM
  exact ⟨δ, d, hj, fun _ _ _ h hi ↦ integrated_curve_derivative S δ d hd h hi⟩

end BMSZ.Counting.Symmetric.Marked.Cartan

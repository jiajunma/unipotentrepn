import CombUnipotent.AC.HomCompactRotation

/-! # Independent rotations on the polynomial null fibre -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000
open BMSZ.AC.TypeA.HomNull BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial

/-- The polynomial action rotates the null variables and preserves the large moment entries. -/
theorem polynomial_rotation {N n : ℕ} {g : GroupLabel} (s : Fin N → Bool) (e : Fin n ≃ Axis g)
    (z : Sites N n → ℂ)
    (hz : ∀ u : Coordinate (AxisSpace N), eval z
      (quadratic (toSmall s (positive g ∘ e)) (toLarge s (positive g ∘ e)) u) = 0)
    (d : ℕ) (hd : 0 < d) :
  ∃ k : compactPart g, ∃ c : ℂ, c^d ≠ 1 ∧
        ∀ p : Pol (Sites N n), eval z
          (BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer.Motion.apply
            (cols s (positive g ∘ e) (HomCompact.compactMatrix e k)) p) = eval (c • z) p := by
  obtain ⟨c, hc, hne⟩ := phase_nontrivial d hd
  have hzero := zero_product s (positive g ∘ e) z hz
  obtain ⟨k, hk⟩ := compact_rotation s e z hzero c hc
  exact ⟨k, c, hne, fun p => evaluation_scalar hk p⟩

end BMSZ.AC.TypeA.HomNull

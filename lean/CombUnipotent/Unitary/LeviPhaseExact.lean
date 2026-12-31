import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseOnto
import CombUnipotent.Unitary.LeviPhaseInjective
import CombUnipotent.Unitary.LeviPhaseImage

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The covered Levi is parametrized without identifying the two sheets. -/
theorem levi_exact (x : (Outer m)ˣ × (Sq g)ˣ × ℂˣ) :
    InLevi m g x ↔ ∃! y, assemble m g y = x := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := levi_onto x hx
    refine ⟨y, hy, ?_⟩
    intro y' hy'
    exact levi_injective m g (hy'.trans hy.symm)
  · rintro ⟨y, hy, _⟩
    rw [← hy]
    exact levi_image y

end BMSZ.TypeA.Induction.Hermitian

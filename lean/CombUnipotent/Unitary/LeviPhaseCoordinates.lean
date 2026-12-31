import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.MixedLevi
import CombUnipotent.Unitary.LeviPhaseCancelled
import CombUnipotent.Unitary.LeviPhaseOrdinary

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}

/-- The three-block condition is exactly the original residual group condition. -/
theorem levi_coordinates (h : (Outer m)ˣ) (v : (Sq g)ˣ) (z : ℂˣ) :
    InLevi m g (h, v, z * correction m g.1 h) ↔ (v, z) ∈ group g := by
  change (Unitary g v.val ∧
      (if g.1 then (z * correction m g.1 h).val ^ 2 =
          (diagonal (g := g) h v).det
        else (z * correction m g.1 h).val = 1)) ↔
    (Unitary g v.val ∧
      (if g.1 then z.val ^ 2 = v.val.det else z.val = 1))
  cases hg : g.1 with
  | false =>
      have hc0 : correction m false h = 1 := by
        have hc := levi_ordinary (g := g) hg h
        simpa [hg] using hc
      simp [hg, hc0]
  | true =>
      have hcancel := levi_cancelled (g := g) hg h v z
      constructor
      · rintro ⟨hu, hphase⟩
        refine ⟨hu, ?_⟩
        have hleft : (z * correction m g.1 h).val ^ 2 =
            (diagonal (g := g) h v).det := by
          simpa [hg] using hphase
        have hright := hcancel.mp hleft
        simpa [hg] using hright
      · rintro ⟨hu, hphase⟩
        refine ⟨hu, ?_⟩
        have hright : z.val ^ 2 = v.val.det := by
          simpa [hg] using hphase
        have hleft := hcancel.mpr hright
        simpa [hg] using hleft

end BMSZ.TypeA.Induction.Hermitian

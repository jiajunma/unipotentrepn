import CombUnipotent.Theory.GoodIntegralOscillatorAntilinear

/-! # The continuous nondegenerate pairing induced by an antilinear equivalence -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open RootDensity ActualMargins ClassicalSpace CompactFrame

namespace Opposite

variable {S T R : ClassicalGroup} {l m : ℕ}

namespace Pair

variable {V W G : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  (E : V ≃L⋆[ℂ] W) {a : G →* (V →L[ℂ] V)} {b : G →* (W →L[ℂ] W)}
  {H : Positive.Form W} (hb : UnitaryForm (fun g ↦ b g) H)
  (he : ∀ g x, E (a g x) = b g (E x))

def form (H : Positive.Form W) : Pairing V W :=
  H.comp E.toLinearEquiv.toLinearMap

omit [IsTopologicalAddGroup V] [IsTopologicalAddGroup W] in
theorem apply (x y) : form E H x y = H (E x) y := rfl

include hb he in
theorem dual : Paired (fun g ↦ a g) (fun g ↦ b g) (form E H) where
  continuous := hb.continuous.comp ((E.continuous.comp continuous_fst).prodMk continuous_snd)
  left x hx := by
    by_contra hn
    have hp := hb.positive _ ((map_ne_zero_iff E E.injective).mpr hn)
    have hz : H (E x) (E x) = 0 := hx (E x)
    simp [hz] at hp
  right y hy := by
    by_contra hn
    have hp := hb.positive y hn
    have hz := hy (E.symm y)
    rw [apply,E.apply_symm_apply] at hz
    simp [hz] at hp
  adjoint g x y := by
    rw [apply,apply,he,← hb.invariant g (b g⁻¹ (E x)) y]
    change H _ _ = H ((b g * b g⁻¹) (E x)) _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl

end Pair
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

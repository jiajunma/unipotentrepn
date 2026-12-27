import CombUnipotent.Cartans.RealMatrixQRegister

/-! # The real component is selected by the sign of the Pfaffian at a half-neutral point -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}

variable {t : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} (p : Standard.Position C H (Chart.quatOrth t 0))
open Theory Theory.Central Analysis.SectionTen
open Construction
variable {D : LocalData} {S : InductionStep.Stage} (P : Parameters D S)

open Orbit
variable [FiniteDimensional ℂ V] {x : Doubled (Fin t) → ℤ}

theorem target_eq {xs : DualPart} (hx : Weights xs x) :
    target xs = (-1:ℂ)^t * positiveProduct x := by
  have he := hx.size
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at he
  rw [target,hx.unsigned,show xs.sum / 4 = t by omega]

theorem realize_character (hx : Weights S.rows x)
    (hd : S.rows.sum % 2 = 0) (hv : ∀ a ∈ S.rows, a % 2 = 0)
    (hk : S.sig.kind = .Dstar) (hn : S.rows ≠ []) :
    Realized C (lagrangian p (signed x)) ↔
      product x = (register P).χ (register P).F.w := by
  rw [register_value P hk hn, target_eq hx]
  exact pfaffian_iff p x (hx.nonzero hd hv)

theorem register_iff (he : P.χ P.F.w = Pfaffian.value S.rows)
    (hd : S.rows.sum % 2 = 0) (hv : ∀ a ∈ S.rows, a % 2 = 0) :
    P.χ P.F.w = target S.rows ↔ Even (S.rows.sum / 4) := by
  have hn := (Pfaffian.very_even S.rows hd).mpr hv
  rw [he,target,neg_one_pow_eq_ite]
  by_cases h : Even (S.rows.sum / 4)
  · simp [h]
  · simp [h]
    exact fun h' ↦ hn (neg_eq_self.mp h'.symm)

end BMSZ.Counting.RealMatrix.QuaternionOrientation

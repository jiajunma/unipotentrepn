import CombUnipotent.AC.Annihilator
import CombUnipotent.Analysis.IntegralCycleReflectionLaw
import CombUnipotent.Analysis.IntegralCycleReflectionChange

/-! # Classical compact covers with the prescribed vacuum character -/

noncomputable section
namespace BMSZ.AC
open Module Orbit ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Cycle Cycle.Stabilizer Cycle.Stabilizer.SquareRoot
open OrbitFibre OrbitFibre.Polarized Graded
open scoped Classical


namespace CompactVacuum

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (Q : ClassicalSpace V) (k : Analysis.Kind) (e : ℤ)

/-- This includes the empty determinant and arbitrary negative powers. -/
theorem linear_vacuum (hk : k ≠ .M) :
    ∃ p : Poly V, ∀ x, ev ((cover Q k e).rep x).toLinearMap p = (cover Q k e).vacuum x := by
  obtain ⟨p,hp⟩ := grade_zpow (cover Q k e) e
  refine ⟨p,fun x ↦ ?_⟩
  rw [hp,SquareRoot.det,SquareRoot.vacuum,SquareRoot.line,if_neg hk]
  rfl

theorem deck_square : deck Q * deck Q = 1 := by
  apply SquareRoot.ext Q .M
  · rw [map_mul,map_one,show projection Q .M (deck Q) = 1 from rfl,one_mul]
  rw [map_mul,map_one,show root Q .M (deck Q) = -1 from rfl,neg_mul_neg,one_mul]

theorem metaplectic_square :
    ∃ p : Poly V, ∀ x, ev ((cover Q .M e).rep x).toLinearMap p = (cover Q .M e).vacuum x ^ 2 := by
  obtain ⟨p,hp⟩ := grade_zpow (cover Q .M e) e
  refine ⟨p,fun x ↦ ?_⟩
  rw [hp,SquareRoot.det,← SquareRoot.square Q .M rfl,SquareRoot.vacuum,SquareRoot.line,if_pos rfl]
  rw [← zpow_ofNat,← zpow_mul,mul_comm,zpow_mul,zpow_ofNat]

/-- The signed kernel gives faithfulness even for the rank-zero cover. -/
theorem classical_cover
    (h : k = .M → ∀ x, projection Q k x = 1 → x ≠ 1 → (cover Q k e).vacuum x = -1) :
    ClassicalCover (cover Q k e) := by
  by_cases hk : k = .M
  · subst k
    refine ⟨.inr ⟨deck Q,rfl,h rfl _ rfl (deck_nontrivial Q),deck_square Q,
      deck_central Q⟩,?_,metaplectic_square Q e⟩
    intro x y he
    have hp : projection Q .M x = projection Q .M y := Subtype.ext (congrArg Prod.fst he)
    have hv : (cover Q .M e).vacuum x = (cover Q .M e).vacuum y := congrArg Prod.snd he
    by_contra hxy
    have hd := h rfl (x*y⁻¹) (by rw [map_mul,hp,← map_mul,mul_inv_cancel,map_one])
      (fun hx ↦ hxy (mul_inv_eq_one.mp hx))
    rw [map_mul,hv,← map_mul,mul_inv_cancel,map_one] at hd
    norm_num at hd
  obtain ⟨p,hp⟩ := linear_vacuum Q k e hk
  refine ⟨.inl ⟨p,hp⟩,?_,⟨p^2,fun x ↦ by rw [map_pow,hp]⟩⟩
  intro x y he
  apply (SquareRoot.linear Q k hk).injective
  exact Subtype.ext (congrArg Prod.fst he)

theorem odd_cover (he : k = .M → e % 2 = 1) : ClassicalCover (cover Q k e) :=
  classical_cover Q k e (fun hk ↦ genuine hk (he hk))

end CompactVacuum

end BMSZ.AC

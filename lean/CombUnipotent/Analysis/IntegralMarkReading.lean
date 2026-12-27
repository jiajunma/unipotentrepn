import CombUnipotent.Analysis.IntegralMarkVacuum

/-! # Levi characters and their orthogonal signs in (9.16) -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}

/-- The algebraic input from the centralizer Levi in Section 9.3.
After division by η, an algebraic line character is a finite product of
determinants on primitive multiplicity spaces. The unrestricted exponents
on the nonorthogonal factors are not part of the marking. -/
structure Reading (s : Cover G D) (y : Module.End ℂ W) (E : ILS)
    (η : G →* ℂ) (χ : G → ℂ) where
  support : Finset ℕ
  power : ℕ → ℂ → ℤ
  zero : ∀ n, n ∉ support → ∀ a, power n a = 0
  formula : ∀ i : G, Central D y (s.rep i) →
    χ i = η i * ∏ n ∈ support,
      (row D y (s.rep i) n 1 ^ power n 1 * row D y (s.rep i) n (-1) ^ power n (-1))
  marked : ∀ n a, D.d = (-1:ℂ)^n → a = 1 ∨ a = -1 →
    (-1:ℂ)^power n a = signBit (cell E n a)

namespace Reading

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable (r : Reading s y E η χ)
include r

theorem one_row (hi : Central D y (s.rep i)) (n : ℕ)
    (hu : ∀ j, j ≠ n → ∀ a, row D y (s.rep i) j a = 1) :
    χ i = η i * (row D y (s.rep i) n 1 ^ r.power n 1 *
      row D y (s.rep i) n (-1) ^ r.power n (-1)) := by
  rw [r.formula i hi,Finset.prod_eq_single n]
  · intro j _ hj
    simp only [hu j hj,one_zpow,one_mul]
  · intro hn
    simp only [r.zero n hn,zpow_zero,one_mul]

theorem trivial (hi : Central D y (s.rep i))
    (hu : ∀ j a, row D y (s.rep i) j a = 1) : χ i = η i := by
  simp only [r.formula i hi,hu,one_zpow,Finset.prod_const_one,mul_one]

theorem probe (h : Probe D y (s.rep i) n a) (hD : D.d = (-1:ℂ)^n) :
    χ i = η i * signBit (cell E n a) := by
  rw [r.one_row h.toCentral n (fun j hj b ↦ by simp [h.test,hj]),h.test,h.test]
  rcases h.sign with rfl|rfl <;>
    simp [show (-1:ℂ) ≠ 1 by norm_num,show (1:ℂ) ≠ -1 by norm_num,r.marked n 1 hD (.inl rfl),
      r.marked n (-1) hD (.inr rfl)]

end Reading

end BMSZ.ClassicalSpace.PolarOrbit

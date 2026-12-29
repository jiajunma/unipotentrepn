import CombUnipotent.Analysis.IntegralGradedSymbol

/-! # The first homogeneous component sees only the constant term
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment
open scoped Classical

variable {V M : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup M]
    [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]

theorem leading_term (E : ℕ → Module.End ℂ M)
    (hz : ∀ a : Coordinate V, ∀ x : M, E 0 ((MvPolynomial.X a : Poly V) • x) = 0)
    (hs : ∀ n : ℕ, ∀ a : Coordinate V, ∀ x : M,
      E (n+1) ((MvPolynomial.X a : Poly V) • x) = (MvPolynomial.X a : Poly V) • E n x)
    (x : M) (n : ℕ) (hx : ∀ k < n, E k x = 0) (p : Poly V) :
  ∀ k ≤ n, E k (p • x) = ev 0 p • E k x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      intro k hk
      change E k (algebraMap ℂ (Poly V) c • x) = _
      rw [IsScalarTower.algebraMap_smul (Poly V) c x, map_smul]
      simp [ev]
  | add p q hp hq =>
      intro k hk
      rw [add_smul, map_add, hp k hk, hq k hk]
      simp [ev, add_smul]
  | mul_X p a hp =>
      intro k hk
      rw [mul_comm p (MvPolynomial.X a : Poly V), mul_smul]
      cases k with
      | zero =>
          rw [hz a (p • x)]
          simp [ev]
      | succ m =>
          have hmn : m < n := Nat.lt_of_succ_le hk
          rw [hs m a (p • x), hp m (Nat.le_of_lt hmn), hx m hmn]
          simp [ev]

end BMSZ.AC.Rees

import CombUnipotent.Symmetric.MarkedWeightSquare

/-! # Bounds in the entries and inverse entries of a diagonal matrix -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Finset Det

variable {n : ℕ} {x : Marked n} {u : Bool} {w : Fin n → ℤ} {R : ℝ}

def EntryBound (z : x.torus u) (R : ℝ) : Prop :=
  1 ≤ R ∧ ∀ i, ‖values z i‖ ≤ R ∧ ‖(values z i)⁻¹‖ ≤ R

theorem zpow_bound {a : ℂ} (ha : ‖a‖ ≤ R) (hi : ‖a⁻¹‖ ≤ R) (m : ℤ) :
    ‖a ^ m‖ ≤ R ^ m.natAbs := by
  cases m with
  | ofNat k =>
    change ‖a ^ (k : ℤ)‖ ≤ R ^ k
    rw [zpow_natCast, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ha k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hi (k+1)

theorem lattice_bound (w : Fin n → ℤ) {z : x.torus u} (hz : EntryBound z R) :
    ‖x.latticeChar u w z‖ ≤ R ^ (∑ i, (w i).natAbs) := by
  change ‖∏ i, values z i ^ w i‖ ≤ _
  rw [norm_prod, ← prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
    zpow_bound (hz.2 i).1 (hz.2 i).2 _

theorem root_bound {c : ℂ} (h : ‖c‖ ^ 2 ≤ R) (hr : 1 ≤ R) : ‖c‖ ≤ R := by
  have h₀ : 0 ≤ R := zero_le_one.trans hr
  exact (sq_le_sq₀ (norm_nonneg _) h₀).mp (h.trans (by nlinarith))

theorem HasWeight.growth {χ : x.torus u →* ℂ} (h : HasWeight χ w)
    (z : x.torus u) (hz : EntryBound z R) : ‖χ z‖ ≤ R ^ (∑ i, (w i).natAbs) :=
  root_bound ((h.norm_square z).le.trans (lattice_bound w hz)) (one_le_pow₀ hz.1)

theorem Det.HasLiftWeight.growth {χ : x.detCover →* ℂ} (h : HasLiftWeight χ w)
    (g : x.detCover) (hz : EntryBound (project x g) R) :
    ‖χ g‖ ≤ R ^ (∑ i, (w i).natAbs) :=
  root_bound ((h.norm_square g).le.trans (lattice_bound w hz)) (one_le_pow₀ hz.1)

end BMSZ.Counting.Symmetric.Marked

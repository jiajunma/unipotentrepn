import CombUnipotent.AC.HomBlockCover

/-! # Integral powers for either phase of the signed vacuum -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open scoped Classical

variable {K : Type} [Group K]

/-- The first determinant is the numerator in the unsigned ratio.
The two compact factors use opposite orders. -/
def ratio (cv : Bool) (a b : ℕ) (Z P Q : K →* ℂˣ) : K →* ℂˣ :=
  if cv then (Z / Q) ^ ((a : ℤ) - b)
  else (P / Q) ^ (((a : ℤ) - b) / 2)

theorem ratio_square (cv : Bool) (a b : ℕ) (hp : cv = true ↔ (a + b) % 2 = 1)
    (Z P Q : K →* ℂˣ) (x : K) (hz : cv = true → Z x ^ 2 = P x * Q x) :
    ratio cv a b Z P Q x ^ 2 = (P x / Q x) ^ a / (P x / Q x) ^ b := by
  have hs (u : ℂˣ) : u ^ ((a : ℤ) - b) = u ^ a / u ^ b := by
    rw [zpow_sub,zpow_natCast,zpow_natCast,div_eq_mul_inv]
  rw [← hs]
  cases cv
  · have he : (((a : ℤ) - b) / 2) * 2 = (a : ℤ) - b := by
      have hn : (a + b) % 2 ≠ 1 := fun h ↦ Bool.false_ne_true (hp.mpr h)
      omega
    change ((P x / Q x) ^ (((a : ℤ) - b) / 2)) ^ 2 = _
    rw [← zpow_natCast _ 2,← zpow_mul]
    exact congrArg (fun m : ℤ ↦ (P x / Q x) ^ m) he
  · have hd : (Z x / Q x) ^ 2 = P x / Q x := by
      rw [div_pow,hz rfl,pow_two]
      exact (Group.isUnit (Q x)).mul_div_mul_right (P x) (Q x)
    change ((Z x / Q x) ^ ((a : ℤ) - b)) ^ 2 = _
    rw [← hd,← zpow_natCast _ 2,← zpow_natCast _ 2]
    exact zpow_comm _ _ _

theorem ratio_deck (cv : Bool) (a b : ℕ) (hp : cv = true ↔ (a + b) % 2 = 1)
    (Z P Q : K →* ℂˣ) (x : K) (hu : P x = 1) (hv : Q x = 1)
    (hs : cv = true → Z x ^ 2 = 1) (ho : cv = false → Z x = 1) :
    ratio cv a b Z P Q x = Z x := by
  cases cv
  · change (P x / Q x) ^ (((a : ℤ) - b) / 2) = Z x
    rw [hu,hv,div_one,one_zpow,ho rfl]
  · have he : (a : ℤ) - b = 2 * (((a : ℤ) - b) / 2) + 1 := by
      have hn := hp.mp rfl
      omega
    change (Z x / Q x) ^ ((a : ℤ) - b) = Z x
    rw [hv,div_one,he,zpow_add,zpow_mul,show Z x ^ (2 : ℤ) = 1 by exact hs rfl,
      one_zpow,one_mul,zpow_one]

end BMSZ.AC.TypeA.HomCompact

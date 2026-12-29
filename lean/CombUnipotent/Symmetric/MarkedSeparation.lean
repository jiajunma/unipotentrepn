import CombUnipotent.Symmetric.MarkedTorus

/-! # Separation of the numbered eigenlines by actual points of the real torus -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open scoped ComplexConjugate

variable {n : ℕ} (x : Marked n) (u : Bool)

/-- Distinguish one chosen letter. Use the sign on singles, a nonreal
unit on a linear pair and two different positive reals on a unitary pair. -/
def probe (i j : Fin n) : ℂ :=
  if j = i then
    if x.partner i = i then -1 else if u then 2 else Complex.I
  else if j = x.partner i then if u then 2⁻¹ else -Complex.I
  else 1

theorem probe_ne (i j : Fin n) : x.probe u i j ≠ 0 := by
  unfold probe
  split_ifs <;> norm_num

theorem probe_real (i : Fin n) : x.realForm u Inv.inv (x.probe u i) := by
  intro j
  have he : x.partner j = i ↔ j = x.partner i := by
    exact ⟨fun e ↦ (x.twice j).symm.trans (congrArg x.partner e),
      fun e ↦ (congrArg x.partner e).trans (x.twice i)⟩
  by_cases hi : x.partner i = i
  · rw [hi] at he
    cases u <;> by_cases hj : j = i <;> simp [probe, hi, he, hj]
  have ht : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  by_cases hj : j = i
  · subst j
    cases u <;> simp [probe, hi, ht]
  by_cases hk : j = x.partner i
  · subst j
    cases u <;> simp [probe, hi, x.twice i, ht, map_inv₀]
  cases u <;> simp [probe, he, hk, hj]

theorem probe_separates {i j : Fin n} (hij : i ≠ j) : x.probe u i i ≠ x.probe u i j := by
  by_cases hi : x.partner i = i
  · norm_num [probe, hi, hij.symm]
  have h1 : Complex.I ≠ 1 := by
    intro e
    have := congrArg Complex.im e
    norm_num at this
  have h2 : Complex.I ≠ -Complex.I := by
    intro e
    have := congrArg Complex.im e
    norm_num at this
  by_cases hk : j = x.partner i
  · cases u <;> norm_num [probe, hi, hij.symm, hk, h2]
  cases u <;> norm_num [probe, hi, hij.symm, hk, h1]

theorem separates {i j : Fin n} (hij : i ≠ j) :
    ∃ z : x.torus u, values z i ≠ values z j :=
  ⟨⟨fun k ↦ Units.mk0 (x.probe u i k) (x.probe_ne u i k), x.probe_real u i⟩,
    x.probe_separates u hij⟩

end BMSZ.Counting.Symmetric.Marked

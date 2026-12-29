import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# From a joint eigenfunctional to a weight vector

The functional is nonzero on some generalized weight space.
On that space Lie's theorem supplies an eigenvector of the
required weight, even when the functional kills that vector.
-/

namespace BMSZ.Counting.Continuation.AV

open LieModule

theorem weight_of_eigenfunctional (L V : Type) [LieRing L] [LieAlgebra ℂ L]
    [LieRing.IsNilpotent L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule L V] [LieModule ℂ L V]
    (φ : V →ₗ[ℂ] ℂ) (χ : L → ℂ) (hne : φ ≠ 0)
    (h : ∀ x : L, ∀ v : V, φ ⁅x,v⁆ = χ x * φ v) :
    ∃ v : V, v ≠ 0 ∧ ∀ x : L, ⁅x,v⁆ = χ x • v := by
  have hex : ∃ ψ : L → ℂ, ∃ u : V, u ∈ genWeightSpace V ψ ∧ φ u ≠ 0 := by
    by_contra hn
    have hle : (⊤ : Submodule ℂ V) ≤ LinearMap.ker φ := by
      have hs := iSup_genWeightSpace_eq_top ℂ L V
      replace hs := congrArg LieSubmodule.toSubmodule hs
      rw [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at hs
      rw [← hs]
      refine iSup_le fun ψ u hu => LinearMap.mem_ker.mpr ?_
      by_contra hnu
      exact hn ⟨ψ, u, hu, hnu⟩
    apply hne
    ext u
    exact LinearMap.mem_ker.mp (hle (show u ∈ (⊤ : Submodule ℂ V) from trivial))
  obtain ⟨ψ, u, hu, hφu⟩ := hex
  have heq : χ = ψ := by
    funext x
    obtain ⟨k, hk⟩ := (mem_genWeightSpace V ψ u).mp hu x
    let T : Module.End ℂ V := toEnd ℂ L V x - ψ x • 1
    change (T ^ k) u = 0 at hk
    have hp : ∀ n : ℕ, φ ((T ^ n) u) = (χ x - ψ x) ^ n * φ u := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ' T]
        change φ (⁅x, (T ^ n) u⁆ - ψ x • (T ^ n) u) = _
        rw [map_sub, h, map_smul, smul_eq_mul, ← sub_mul, ih,
          pow_succ' (χ x - ψ x), mul_assoc]
    have hz := hp k
    rw [hk, map_zero] at hz
    by_contra hne'
    exact mul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr hne')) hφu hz.symm
  subst ψ
  let N := genWeightSpace V χ
  have hu0 : u ≠ 0 := fun hu' => hφu (hu' ▸ map_zero φ)
  let : Nontrivial N :=
    nontrivial_of_ne (⟨u, hu⟩ : N) 0 (fun he => hu0 (congrArg Subtype.val he))
  obtain ⟨mu, hmu⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ L N
  let : Nontrivial (weightSpace N mu) := hmu
  obtain ⟨w, hw⟩ := exists_ne (0 : weightSpace N mu)
  let v : V := w.val.val
  have hv : v ≠ 0 := by
    intro he
    apply hw
    exact Subtype.ext (Subtype.ext he)
  refine ⟨v, hv, fun x => ?_⟩
  have hwx : ⁅x, v⁆ = mu x • v :=
    congrArg Subtype.val ((mem_weightSpace (⇑mu) w.val).mp w.property x)
  obtain ⟨k, hk⟩ := (mem_genWeightSpace V χ v).mp w.val.property x
  let T : Module.End ℂ V := toEnd ℂ L V x - χ x • 1
  change (T ^ k) v = 0 at hk
  have hTv : T v = (mu x - χ x) • v := by
    change ⁅x, v⁆ - χ x • v = _
    rw [hwx, sub_smul]
  have hp : ∀ n : ℕ, (T ^ n) v = (mu x - χ x) ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' T]
      change T ((T ^ n) v) = _
      rw [ih, map_smul, hTv, smul_smul, pow_succ]
  have he : mu x = χ x := by
    by_contra hne'
    rw [hp] at hk
    exact smul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr hne')) hv hk
  rw [hwx, he]

end BMSZ.Counting.Continuation.AV

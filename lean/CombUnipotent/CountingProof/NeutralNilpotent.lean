import CombUnipotent.CountingProof.NeutralOperators

/-! # Nilpotence of the raising and lowering operators

If the commutator with H multiplies T by a nonzero scalar, every
nonzero power of T is an eigenvector for that commutator. Their
eigenvalues are distinct. Finite dimension forces some power to vanish.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem commute_power (H T : Module.End ℂ V) (c : ℂ)
    (h : ∀ x, H (T x) - T (H x) = c • T x) (r : ℕ) (x : V) :
    H ((T^r) x) - (T^r) (H x) = ((r : ℂ) * c) • (T^r) x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have u := sub_eq_iff_eq_add.mp (h ((T^r) x))
    have v := sub_eq_iff_eq_add.mp ih
    simp only [pow_succ', Module.End.mul_eq_comp, comp_apply, u, v, map_add, map_smul, Nat.cast_succ]
    module

theorem nilpotent_of_commutator [FiniteDimensional ℂ V] (H T : Module.End ℂ V)
    {c : ℂ} (hc : c ≠ 0) (h : ∀ x, H (T x) - T (H x) = c • T x) : IsNilpotent T := by
  by_contra hn
  have hne : ∀ r : ℕ, T^r ≠ 0 := fun r hr ↦ hn ⟨r, hr⟩
  have hi : Function.Injective (fun r : ℕ ↦ (r : ℂ) * c) := by
    intro i j hij
    exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hc hij)
  have hv (r : ℕ) : (difference H H).HasEigenvector ((r : ℂ) * c) (T^r) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne r⟩
    exact LinearMap.ext (commute_power H T c h r)
  have hf := ((difference H H).eigenvectors_linearIndependent' _ hi (fun r ↦ T^r) hv).finite
  exact not_finite ℕ

theorem raising_nilpotent [FiniteDimensional ℂ V] (A : Triple V) : IsNilpotent A.E :=
  nilpotent_of_commutator A.H A.E (c := 2) (by norm_num) A.he

theorem lowering_nilpotent [FiniteDimensional ℂ V] (A : Triple V) : IsNilpotent A.F :=
  nilpotent_of_commutator A.H A.F (c := -2) (by norm_num) A.hf
end BMSZ.Counting.Neutral

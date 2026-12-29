import CombUnipotent.Annihilator.RootInteger

/-! # Injectivity of the raising-lowering composite at weight two

The nonzero coefficients in the raising string rule out a kernel.
-/

namespace BMSZ.Counting.Continuation.AV

open Module LieModule
open scoped Classical

theorem LieData.ef_two (D : LieData) {h e f x : D.L} (t : IsSl2Triple h e f)
    (hx : ⁅h,x⁆ = (2 : ℂ) • x) (hzero : ⁅e,⁅f,x⁆⁆ = 0) : x = 0 := by
  let E := toEnd ℂ D.L D.L e
  let H := toEnd ℂ D.L D.L h
  have hfe : ⁅f,e⁆ = -h := by
    rw [← lie_skew, t.lie_e_f]
  have raise (i : ℕ) : (E^(i+1)) x = ⁅e,(E^i) x⁆ := by
    rw [pow_succ']
    rfl
  -- Commuting f past e subtracts the current weight at each step.
  have lower (i : ℕ) :
      ⁅f,(E^(i+1)) x⁆ = -(((i : ℂ)+1)*((i : ℂ)+2)) • ((E^i) x) := by
    induction i with
    | zero =>
      change ⁅f,⁅e,x⁆⁆ = -((((0 : ℕ) : ℂ)+1)*(((0 : ℕ) : ℂ)+2)) • x
      rw [leibniz_lie, hfe, neg_lie, hx, hzero]
      simp
    | succ i ih =>
      rw [raise (i+1), leibniz_lie, hfe, neg_lie, t.lie_h_pow_toEnd_e hx (i+1),
        ih, lie_smul, ← raise i, ← neg_smul, ← add_smul]
      congr 1
      push_cast
      ring
  by_contra hne
  -- A nonterminating string would give infinitely many distinct eigenvalues.
  have stop : ∃ k : ℕ, (E^k) x = 0 := by
    by_contra! hall
    let g : ℕ → ℂ := fun n ↦ 2 + 2*n
    have hg : Function.Injective g := by
      intro i j eq
      simpa [g, mul_eq_mul_left_iff] using eq
    apply Set.infinite_range_of_injective hg
    apply H.finite_hasEigenvalue.subset
    rintro _ ⟨i,rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (t.lie_h_pow_toEnd_e hx i), hall i⟩)
  obtain ⟨i,hi,hj⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (show (E^0) x ≠ 0 by simpa using hne) stop
  -- The lowering coefficient at the last nonzero vector cannot vanish.
  have hc : -(((i : ℂ)+1)*((i : ℂ)+2)) ≠ 0 := by
    apply neg_ne_zero.mpr
    apply mul_ne_zero
    · exact_mod_cast (show i + 1 ≠ 0 by omega)
    · exact_mod_cast (show i + 2 ≠ 0 by omega)
  have hz := lower i
  rw [hj, lie_zero] at hz
  exact (smul_ne_zero hc hi) hz.symm

end BMSZ.Counting.Continuation.AV

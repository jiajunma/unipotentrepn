import CombUnipotent.Annihilator.RootInteger

/-!
# Reflections of adjoint weights

Raise a weight vector to the end of its string and lower it to the
reflected weight. Interchange the two ends for negative coroot pairings.
The weight calculation is simultaneous on the full Cartan.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module LieModule
open scoped Classical

variable {D : LieData} {B : Flag D}

namespace Flag.Roots

private theorem adjoint_pow_shift (D : LieData) {u e x : D.L} {a b : ℂ}
    (he : ⁅u,e⁆ = a • e) (hx : ⁅u,x⁆ = b • x) (n : ℕ) :
    ⁅u, (toEnd ℂ D.L D.L e ^ n) x⁆ =
      (b + (n : ℂ) * a) • (toEnd ℂ D.L D.L e ^ n) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ']
    change ⁅u, ⁅e, (toEnd ℂ D.L D.L e ^ n) x⁆⁆ =
      (b + ((n + 1 : ℕ) : ℂ) * a) • ⁅e, (toEnd ℂ D.L D.L e ^ n) x⁆
    rw [leibniz_lie, he, ih, smul_lie, lie_smul, ← add_smul]
    congr 1
    push_cast
    ring

private theorem lower_root_string {h e f x : D.L} {α β : B.Weight}
    (t : IsSl2Triple h e f) (he : B.HasRoot α e) (hf : B.HasRoot (-α) f)
    (hx : B.HasRoot β x) (m : ℕ) (hm : ⁅h,x⁆ = (m : ℂ) • x) :
    ∃ y : D.L, B.HasRoot (β - (m : ℂ) • α) y := by
  let E := toEnd ℂ D.L D.L e
  let F := toEnd ℂ D.L D.L f
  let H := toEnd ℂ D.L D.L h
  have stop : ∃ k : ℕ, (E ^ k) x = 0 := by
    by_contra! hne
    let g : ℕ → ℂ := fun n ↦ (m : ℂ) + 2 * n
    have hg : Function.Injective g := by
      intro i j eq
      simpa [g, mul_eq_mul_left_iff] using eq
    apply Set.infinite_range_of_injective hg
    apply H.finite_hasEigenvalue.subset
    rintro _ ⟨i, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (t.lie_h_pow_toEnd_e hm i), hne i⟩)
  obtain ⟨r, hr, hs⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (show (E ^ 0) x ≠ 0 by simpa using hx.1) stop
  have p : t.HasPrimitiveVectorWith ((E ^ r) x) ((m : ℂ) + 2 * (r : ℂ)) := by
    refine ⟨hr, t.lie_h_pow_toEnd_e hm r, ?_⟩
    rw [pow_succ'] at hs
    exact hs
  have hn : (m : ℂ) + 2 * (r : ℂ) = ((m + 2 * r : ℕ) : ℂ) := by
    push_cast
    rfl
  refine ⟨(F ^ (m + r)) ((E ^ r) x),
    p.pow_toEnd_f_ne_zero_of_eq_nat hn (show m + r ≤ m + 2 * r by omega), ?_⟩
  intro u
  have hu := adjoint_pow_shift D (he.2 u) (hx.2 u) r
  have hv := adjoint_pow_shift D (hf.2 u) hu (m + r)
  rw [LinearMap.neg_apply] at hv
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have eq : β u + (r : ℂ) * α u + ((m + r : ℕ) : ℂ) * -α u =
      β u - (m : ℂ) * α u := by
    push_cast
    ring
  rw [eq] at hv
  exact hv

theorem reflect_hasRoot (R : B.Roots) (α : R.positive) {β : B.Weight} {x : D.L}
    (hx : B.HasRoot β x) : ∃ y : D.L, B.HasRoot (R.reflect α β) y := by
  obtain ⟨e, f, he, hf, t⟩ := R.triple α
  obtain ⟨n, hn⟩ := D.integer t x hx.1 _ (hx.2 (R.coroot α.val))
  rw [R.reflect_apply, hn]
  cases n with
  | ofNat m =>
    change β (R.coroot α.val) = ((m : ℤ) : ℂ) at hn
    rw [Int.cast_natCast] at hn
    change ∃ y : D.L, B.HasRoot (β - ((m : ℤ) : ℂ) • α.val) y
    rw [Int.cast_natCast]
    apply lower_root_string t he hf hx m
    rw [hx.2 _, hn]
  | negSucc m =>
    have t' : IsSl2Triple (-(R.coroot α.val).val) f e := by
      obtain ⟨hne, hef, _, _⟩ := t
      refine ⟨neg_ne_zero.mpr hne, ?_, ?_, ?_⟩
      · rw [← hef]
        exact (lie_skew f e).symm
      · rw [neg_lie, hf.2 _, LinearMap.neg_apply, R.pair _ α.prop,
          neg_smul, neg_neg, two_smul, two_smul]
      · rw [neg_lie, he.2 _, R.pair _ α.prop, two_smul, two_smul]
    have he' : B.HasRoot (-(-α.val)) e := by simpa using he
    change β (R.coroot α.val) = ((-((m + 1 : ℕ) : ℤ)) : ℂ) at hn
    rw [Int.cast_natCast] at hn
    have hm : ⁅-(R.coroot α.val).val, x⁆ = ((m + 1 : ℕ) : ℂ) • x := by
      rw [neg_lie, hx.2 _, hn, neg_smul, neg_neg]
    change ∃ y : D.L,
      B.HasRoot (β - ((-((m + 1 : ℕ) : ℤ)) : ℂ) • α.val) y
    rw [Int.cast_natCast, neg_smul, ← smul_neg]
    exact lower_root_string t' hf he' hx (m + 1) hm

end Flag.Roots
end BMSZ.Counting.Continuation.AV

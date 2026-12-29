import CombUnipotent.AC.Block

/-! # A skew perturbation and the common rows of two strata -/

noncomputable section
namespace BMSZ.AC.Rows
open Module LinearMap ClassicalSpace Orbit

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}
  {x : Module.End ℂ V} {a o : Bool} {n : ℕ} {s t r : Multiset ℕ}

/-- Pair an extra arrow with its skew adjoint. -/
def bridge (P : ClassicalSpace V) (u v : V) : Module.End ℂ V :=
  (P.B u).smulRight v - P.ε • (P.B v).smulRight u

theorem bridge_apply (P : ClassicalSpace V) (u v w : V) :
    bridge P u v w = P.B u w • v - (P.ε * P.B v w) • u := by
  change P.B u w • v - P.ε • P.B v w • u = _
  rw [smul_smul]

theorem bridge_skew (P : ClassicalSpace V) (u v : V) : bridge P u v ∈ P.g := by
  intro x y
  rw [bridge_apply, bridge_apply, map_sub, LinearMap.sub_apply, map_sub]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [P.B_swap v x, P.B_swap u x]
  linear_combination -(P.B v y * P.B u x) * P.ε_sq

theorem EndAt.unscale {c : ℂ} {v : V} (hc : c ≠ 0) (h : EndAt x n (c • v)) :
    EndAt x n v := by
  obtain ⟨he, hm⟩ := h
  rw [map_smul] at he
  exact ⟨(smul_eq_zero.mp he).resolve_left hc,
    (Submodule.smul_mem_iff (range (x^(n-1))) hc).mp hm⟩

theorem range_of_power {j k : ℕ} {v : V} (h : j ≤ k) (hv : (x^j) v = 0) :
    (x^k) v = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, Module.End.mul_eq_comp, comp_apply, hv, map_zero]

theorem Family.constant (o a : Bool) (n : ℕ) (ha : a = false → single o (n+1)) :
    Family o (Block.lengths a n) (Block.lengths a n) := by
  obtain ⟨W, _, _, _, ⟨A⟩⟩ := block_exists o a n ha
  refine ⟨W, inferInstance, inferInstance, inferInstance, A.P, A.T, 0, A.he, A.hd, A.skew,
    A.P.g.zero_mem, A.profile, fun z _ ↦ ?_⟩
  simpa only [smul_zero,add_zero] using A.profile

theorem pairedParts.nil (o : Bool) : pairedParts o 0 := by simp [pairedParts]

theorem pairedParts.one (h : single o n) : pairedParts o (n ::ₘ 0) := by
  intro m _ hm
  have ne : m ≠ n := by
    rintro rfl
    cases o <;> simp [single, Nat.odd_iff, Nat.even_iff] at h hm <;> omega
  simp [ne]

theorem pairedParts.two (o : Bool) (n : ℕ) : pairedParts o (n ::ₘ n ::ₘ 0) := by
  intro m _ _
  by_cases h : m = n
  · subst m
    simp
  · simp [h]

theorem Family.restore (h : Family o s t) (hr : pairedParts o r) :
    Family o (s+r) (t+r) := by
  induction r using Multiset.case_strongInductionOn with
  | h₀ => simpa using h
  | h₁ k r ih =>
      cases k with
      | zero =>
        have hp : pairedParts o r := by
          intro m hm hm'
          simpa [hm.ne, hm.ne'] using hr m hm hm'
        exact (ih r le_rfl hp).relabel (by simp) (by simp)
      | succ k =>
        by_cases hs : single o (k+1)
        · have hp : pairedParts o r := by
            apply pairedParts.cancel (s := (k+1) ::ₘ 0) _ (pairedParts.one hs)
            simpa using hr
          have a := (ih r le_rfl hp).add
            (Family.constant o false k fun _ ↦ hs)
          exact a.relabel (by intro j; simp [Block.lengths, residual]; omega)
            (by intro j; simp [Block.lengths, residual]; omega)
        · have hn : single (!o) (k+1) := by
            cases o <;> simp [single, Nat.odd_iff, Nat.even_iff] at hs ⊢ <;> omega
          have hm : k+1 ∈ r := by
            by_contra he
            have hh := hr (k+1) (by omega) hn
            rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr he] at hh
            simp at hh
          obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hm
          subst r
          have hp : pairedParts o u := by
            apply pairedParts.cancel (s := (k+1) ::ₘ (k+1) ::ₘ 0) _ (pairedParts.two _ _)
            simpa using hr
          have a := (ih u (Multiset.le_cons_self _ _) hp).add
            (Family.constant o true k (by simp))
          exact a.relabel (by intro j; simp [Block.lengths, residual]; omega)
            (by intro j; simp [Block.lengths, residual]; omega)

end BMSZ.AC.Rows

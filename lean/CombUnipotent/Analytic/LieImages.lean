import CombUnipotent.Analytic.Comparison

/-! # Lie homomorphisms on triples, weights and centralizers -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem pull_even {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M)
    (hi : Function.Injective A) {h : L} (he : EvenWeights (A h)) :
    EvenWeights h := by
  apply (even_weight_vectors h).2
  intro v hv a ha
  apply (even_weight_vectors (A h)).1 he (A v) _ a
  · rw [← LieHom.map_lie A h v, ha, map_smul]
  · intro hav
    exact hv (hi (hav.trans (map_zero A).symm))

theorem map_triple {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M) {h e f : L}
    (t : Triple h e f) :
    Triple (A h) (A e) (A f) := by
  rcases t with t | ⟨rfl, rfl, rfl⟩
  · have hef : ⁅A e, A f⁆ = A h := by
      rw [← LieHom.map_lie, t.lie_e_f]
    have he : ⁅A h, A e⁆ = (2 : ℕ) • A e := by
      rw [← LieHom.map_lie, t.lie_h_e_nsmul, map_nsmul]
    have hf : ⁅A h, A f⁆ = -((2 : ℕ) • A f) := by
      rw [← LieHom.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul]
    by_cases hh : A h = 0
    · right
      rw [hh, zero_lie] at he hf
      have he' : (2 : ℕ) • A e = 0 := he.symm
      have hf' : (2 : ℕ) • A f = 0 := neg_eq_zero.mp hf.symm
      rw [← Nat.cast_smul_eq_nsmul ℂ] at he' hf'
      exact ⟨hh, (smul_eq_zero.mp he').resolve_left (by norm_num),
        (smul_eq_zero.mp hf').resolve_left (by norm_num)⟩
    · exact Or.inl ⟨hh, hef, he, hf⟩
  · exact Or.inr ⟨map_zero A, map_zero A, map_zero A⟩

theorem fix_preimage {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M)
    (ha : Function.Injective A) (x : L) :
    Submodule.comap A.toLinearMap (lieFix (A x)) = lieFix x := by
  apply Submodule.ext
  intro v
  change ⁅A x, A v⁆ = 0 ↔ ⁅x, v⁆ = 0
  rw [← LieHom.map_lie A x v, ← map_zero A, ha.eq_iff]

theorem fix_bracket {L : Type*} [ComplexLie L] {x y z : L} (hy : y ∈ lieFix x) (hz : z ∈ lieFix x) :
    ⁅y, z⁆ ∈ lieFix x := by
  change ⁅x, y⁆ = 0 at hy
  change ⁅x, z⁆ = 0 at hz
  change ⁅x, ⁅y, z⁆⁆ = 0
  rw [leibniz_lie, hy, hz, zero_lie, lie_zero, add_zero]

theorem fix_pair_span {L : Type*} [ComplexLie L] (x y : L) (a b : ℂ) :
    lieFix x ⊓ lieFix y ≤ lieFix (a • x + b • y) := by
  intro v hv
  change ⁅x, v⁆ = 0 ∧ ⁅y, v⁆ = 0 at hv
  change ⁅a • x + b • y, v⁆ = 0
  rw [add_lie, smul_lie, smul_lie, hv.1, hv.2, smul_zero, smul_zero, zero_add]

end BMSZ.Counting.Analytic

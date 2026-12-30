import CombUnipotent.Theory.JAMSReflectedRelations

/-! # Reflected equations on a subspace and normalized brackets -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.Highest

theorem normalized_opposite {V : Type} [AddCommGroup V] [Module ℂ V] (H E F : Module.End ℂ V) (r t
    a : ℂ) (ht : t * a = r) (h : E * F - F * E = a • H) :
    E * (t • F) - (t • F) * E = r • H := by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h, smul_smul, ht]

theorem normalized_upper {V : Type} [AddCommGroup V] [Module ℂ V] (H E : Module.End ℂ V) (r m : ℂ)
    (hm : r * m = 2) (h : H * E - E * H = m • E) :
    (r • H) * E - E * (r • H) = E + E := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h, smul_smul, hm, two_smul ℂ]

theorem reflected_commuting {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {X : Fin
    n → Fin n → Module.End ℂ V} (hr : ReflectedRelations f X) (i j : Fin n) :
    X i i * X j j = X j j * X i i := by
  apply sub_eq_zero.mp
  simpa only [projectedWeight, sub_self, zero_smul] using hr.1 i j j

theorem reflected_coroot {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {X : Fin n →
    Fin n → Module.End ℂ V} (hr : ReflectedRelations f X) (i j : Fin n) :
    (X i i - X j j) * X i j - X i j * (X i i - X j j) = projectedIncrement i j • X i j := by
  unfold projectedIncrement
  rw [sub_smul, ← hr.1 i i j, ← hr.1 j i j, sub_mul, mul_sub]
  abel

theorem reflected_generator_relations {f : Family} {n : ℕ} (hc : classicalSize f n) {V : Type}
    [AddCommGroup V] [Module ℂ V] (d : f.U n →ₐ[ℂ] Module.End ℂ V) :
    ReflectedRelations f (fun i j ↦ d (ι ℂ (projectedUnit hc i j))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i j
    simpa only [map_sub, map_mul, map_smul] using congrArg d (enveloping_diagonal hc k i j)
  · intro i j
    simpa only [map_sub, map_mul, map_smul] using congrArg d (enveloping_opposite hc i j)
  · intro i
    simpa only [map_neg] using congrArg d (enveloping_diagonal_rev hc i)

theorem reflected_lower_coroot {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {X :
    Fin n → Fin n → Module.End ℂ V} (hr : ReflectedRelations f X) (i j : Fin n) :
    (X i i - X j j) * X j i - X j i * (X i i - X j j) = -projectedIncrement i j • X j i := by
  have hi := hr.1 i j i
  have hj := hr.1 j j i
  rw [projected_weight_reverse i i j, neg_smul] at hi
  rw [projected_weight_reverse j i j, neg_smul] at hj
  unfold projectedIncrement
  rw [neg_smul, sub_smul, sub_mul, mul_sub]
  have h : (X i i * X j i - X j i * X i i) - (X j j * X j i - X j i * X j j) = -(projectedWeight i i j • X j i - projectedWeight j i j • X j i) := by
    rw [hi, hj]
    abel
  rw [← h]
  abel

theorem reflected_pair_action {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {X :
    Fin n → Fin n → Module.End ℂ V} (hr : ReflectedRelations f X) {μ : Fin n → ℂ} {v : V} (hw :
    TopWeight X μ v) {i j : Fin n} (hij : i < j) :
    X i j (X j i v) + X j i (X i j v) = (oppositeFactor f i j * (μ i - μ j)) • v := by
  refine paired_product (oppositeFactor f i j • (X i i - X j j)) (X i j) (X j i) v _ ?_ (hw.2.2 i j hij) (hr.2.1 i j)
  rw [LinearMap.smul_apply, diagonal_difference _ _ v _ _ (hw.2.1 i) (hw.2.1 j), smul_smul]

theorem reflected_pair_sum {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (μ : Fin n
    → ℂ) (x : Fin n → Fin n → V) (v : V) (h : ∀ i j, i < j → x i j + x j i = (oppositeFactor f i j
    * (μ i - μ j)) • v) :
    (∑ i, ∑ j, if i < j then x i j + x j i else 0) = (∑ i, ∑ j, if i < j then oppositeFactor f i
      j * (μ i - μ j) else 0) • v := by
  simp only [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · rw [if_pos hij, if_pos hij, h i j hij]
  · rw [if_neg hij, if_neg hij, zero_smul]

theorem reflected_raise {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {X : Fin n →
    Fin n → Module.End ℂ V} (hr : ReflectedRelations f X) (μ : Fin n → ℂ) (v : V) (he : ∀ k, X k k
    v = μ k • v) (i j k : Fin n) :
    X k k (X i j v) = (μ k + projectedWeight k i j) • X i j v := by
  have h := congrArg (fun T : Module.End ℂ V ↦ T v) (hr.1 k i j)
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, he k, map_smul, LinearMap.smul_apply] at h
  rw [sub_eq_iff_eq_add.mp h, add_smul, add_comm]

theorem reflected_restrict {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {X : Fin n
    → Fin n → Module.End ℂ V} (hr : ReflectedRelations f X) (S : Submodule ℂ V) (hp : ∀ i j, ∀ v ∈
    S, X i j v ∈ S) :
    ReflectedRelations f (fun i j ↦ (X i j).restrict (hp i j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i j
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun T : Module.End ℂ V ↦ T (z : V)) (hr.1 k i j)
  · intro i j
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun T : Module.End ℂ V ↦ T (z : V)) (hr.2.1 i j)
  · intro i
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun T : Module.End ℂ V ↦ T (z : V)) (hr.2.2 i)

theorem reflected_weight_reverse {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {X :
    Fin n → Fin n → Module.End ℂ V} (hr : ReflectedRelations f X) {μ : Fin n → ℂ} {v : V} (hw :
    TopWeight X μ v) (i : Fin n) :
    μ i.rev = -μ i := by
  apply two_scalars v hw.1
  rw [← hw.2.1 i.rev, hr.2.2, LinearMap.neg_apply, hw.2.1 i, neg_smul]

theorem third_fin_index {n : ℕ} (h : 2 < n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hc : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hle : ({i, j} : Finset (Fin n)).card ≤ 2 := by
      simpa using (Finset.card_insert_le (s := ({j} : Finset (Fin n))) (a := i))
    exact lt_of_le_of_lt hle h
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨k, ?_, ?_⟩
  · intro hki
    apply hk
    simp [hki]
  · intro hkj
    apply hk
    simp [hkj]

end BMSZ.Theory.Paper.JAMS.Family

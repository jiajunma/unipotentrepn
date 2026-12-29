import CombUnipotent.Analytic.Basic

/-! # Adjoint strings and the kernel conditions for the neutral element -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
variable {h e f : L}

/-- The adjoint of a weight vector shifts arbitrary inputs, even outside the weight spaces. -/
theorem weight_pow (x : L) (a : ℂ) (hx : ⁅h, x⁆ = a • x) (n : ℕ) (z : L) :
    ⁅h, (toEnd ℂ L L x ^ n) z⁆ = (toEnd ℂ L L x ^ n) ⁅h, z⁆ + (n * a) • (toEnd ℂ L L x ^ n) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
    rw [leibniz_lie, hx, ih, smul_lie, lie_add, lie_smul, Nat.cast_succ]
    module

theorem raising_weight (t : IsSl2Triple h e f) {v : L} {a : ℂ} (hv : ⁅h, v⁆ = a • v) :
    ⁅h, ⁅e, v⁆⁆ = (a + 2) • ⁅e, v⁆ := by
  simpa [pow_one, toEnd_apply_apply] using t.lie_h_pow_toEnd_e hv 1

theorem lowering_weight (t : IsSl2Triple h e f) {v : L} {a : ℂ} (hv : ⁅h, v⁆ = a • v) :
    ⁅h, ⁅f, v⁆⁆ = (a - 2) • ⁅f, v⁆ := by
  rw [leibniz_lie, t.lie_lie_smul_f ℂ, hv]
  simp only [neg_lie, smul_lie, lie_smul]
  module

theorem shift_of_raising (t : IsSl2Triple h e f) (z : L) (a : ℂ) :
    ⁅e, ⁅h, z⁆ - a • z⁆ = ⁅h, ⁅e, z⁆⁆ - (a + 2) • ⁅e, z⁆ := by
  rw [lie_sub, lie_smul, leibniz_lie h e, t.lie_h_e_smul ℂ, smul_lie]
  module

theorem lowering_kernel_stable (t : IsSl2Triple h e f) {v : L} (hv : ⁅f, v⁆ = 0) :
    ⁅f, ⁅h, v⁆⁆ = 0 := by
  have H := leibniz_lie h f v
  simp only [hv, lie_zero, t.lie_lie_smul_f ℂ, neg_lie, smul_lie, smul_zero, neg_zero, zero_add] at H
  exact H.symm

theorem raising_range_stable (t : IsSl2Triple h e f) {v : L}
    (hv : v ∈ LinearMap.range (toEnd ℂ L L e)) :
    ⁅h, v⁆ ∈ LinearMap.range (toEnd ℂ L L e) := by
  rcases hv with ⟨z, rfl⟩
  refine ⟨⁅h, z⁆ + (2 : ℂ) • z, ?_⟩
  rw [toEnd_apply_apply, toEnd_apply_apply, leibniz_lie h e,
    t.lie_h_e_smul ℂ, smul_lie, lie_add, lie_smul, add_comm]

/-- A nonzero lowest vector cannot have a strictly positive integral weight. -/
theorem nonnegative_primitive [FiniteDimensional ℂ L] (t : IsSl2Triple h e f) {v : L}
    (hv : v ≠ 0) (hf : ⁅f, v⁆ = 0) (n : ℕ) :
    ⁅h, v⁆ ≠ ((n : ℂ) + 2) • v := by
  intro heq
  have p : t.symm.HasPrimitiveVectorWith v (-((n : ℂ) + 2)) :=
    ⟨hv, by rw [neg_lie, heq, neg_smul], hf⟩
  obtain ⟨m, hm⟩ := p.exists_nat
  have hnm : -((n : ℤ) + 2) = (m : ℤ) := by
    apply Int.cast_injective (α := ℂ)
    simpa using hm
  omega

theorem primitive_zero_lowering [FiniteDimensional ℂ L] (t : IsSl2Triple h e f) {v : L}
    (he : ⁅e, v⁆ = 0) (hh : ⁅h, v⁆ = 0) :
    ⁅f, v⁆ = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  · have p : t.HasPrimitiveVectorWith v (0 : ℂ) := by
      refine ⟨hv, ?_, he⟩
      simpa using hh
    have hpow := p.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
    simpa [toEnd_apply_apply] using hpow

/-- Two choices over one raising element differ by a highest vector in its image. -/
theorem neutral_difference (t : IsSl2Triple h e f) {h' f' : L} (s : IsSl2Triple h' e f') :
    h' - h ∈ LinearMap.range (toEnd ℂ L L e) ⊓ LinearMap.ker (toEnd ℂ L L e) := by
  constructor
  · refine ⟨f' - f, ?_⟩
    change ⁅e, f' - f⁆ = h' - h
    rw [lie_sub, s.lie_e_f, t.lie_e_f]
  · change ⁅e, h' - h⁆ = 0
    rw [← lie_skew, sub_lie, s.lie_h_e_smul ℂ, t.lie_h_e_smul ℂ, sub_self, neg_zero]

/-- A nonconstant arithmetic progression of weights cannot persist in finite dimension. -/
theorem nilpotent_detection (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (u : ℕ → V) (a : ℂ) (ha : a ≠ 0) (hu : ∀ n : ℕ, T (u n) = (n * a) • u n) :
    ∃ n, u n = 0 := by
  apply Classical.byContradiction
  intro hn
  have hne : ∀ n, u n ≠ 0 := fun n h => hn ⟨n, h⟩
  have hinj : Function.Injective (fun n : ℕ => (n : ℂ) * a) := by
    intro m n h
    exact Nat.cast_injective (mul_right_cancel₀ ha h)
  apply Set.infinite_range_of_injective hinj
  apply T.finite_hasEigenvalue.subset
  rintro μ ⟨n, rfl⟩
  have hv : T.HasEigenvector ((n : ℂ) * a) (u n) :=
    Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (hu n), hne n⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector hv

theorem nilpotent_descent (V : Type*) [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)
    (S : Submodule ℂ V) (ht : IsNilpotent T) (hs : ∀ v, T v ∈ S → v ∈ S) :
    S = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have hpow : ∀ m : ℕ, ∀ x : V, (T ^ m) x ∈ S → x ∈ S := by
    intro m
    induction m with
    | zero =>
      intro x hx
      simpa using hx
    | succ m ih =>
      intro x hx
      rw [pow_succ] at hx
      exact hs x (ih (T x) hx)
  apply eq_top_iff.mpr
  intro x _
  apply hpow n x
  rw [hn]
  exact S.zero_mem

/-- Pull a vector back across the raising operator using the splitting on a subspace. -/
theorem split_lift (V : Type*) [AddCommGroup V] [Module ℂ V] (E F : Module.End ℂ V)
    (S : Submodule ℂ V) (hd : Disjoint (LinearMap.range E) (LinearMap.ker F))
    (hk : LinearMap.ker E ≤ S) (hs : S ≤ S.map E ⊔ LinearMap.ker F) (v : V) (hv : E v ∈ S) :
    v ∈ S := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hs hv)
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp ha
  have he : E (v - w) = b := by
    rw [map_sub, ← hab, add_sub_cancel_left]
  have hb0 : b = 0 :=
    Submodule.disjoint_def.mp hd b ⟨v - w, he⟩ hb
  have hker : v - w ∈ LinearMap.ker E :=
    LinearMap.mem_ker.mpr (he.trans hb0)
  simpa only [sub_add_cancel] using S.add_mem (hk hker) hw

end BMSZ.Counting.Analytic

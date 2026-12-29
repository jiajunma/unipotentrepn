import CombUnipotent.Analytic.Basic

/-! # Decomposition on stable subspaces and inversion below a weight -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module
variable {L : Type*} [LieRing L] {h e f : L}

/-- The two disjointness conditions force equality of the ranks. -/
theorem cross_split (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (E F : Module.End ℂ V) (d : Disjoint (LinearMap.range E) (LinearMap.ker F))
    (d' : Disjoint (LinearMap.range F) (LinearMap.ker E)) :
    LinearMap.range E ⊔ LinearMap.ker F = ⊤ := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range E) (LinearMap.ker F)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range F) (LinearMap.ker E)
  rw [d.eq_bot, finrank_bot, add_zero] at h₁
  rw [d'.eq_bot, finrank_bot, add_zero] at h₂
  have h₃ := Submodule.finrank_le (LinearMap.range E ⊔ LinearMap.ker F)
  have h₄ := Submodule.finrank_le (LinearMap.range F ⊔ LinearMap.ker E)
  have h₅ := LinearMap.finrank_range_add_finrank_ker E
  have h₆ := LinearMap.finrank_range_add_finrank_ker F
  apply Submodule.eq_top_of_finrank_eq
  omega

theorem restrict_disjoint (V : Type*) [AddCommGroup V] [Module ℂ V] (E F : Module.End ℂ V)
    (S : Submodule ℂ V) (he : ∀ x ∈ S, E x ∈ S) (hf : ∀ x ∈ S, F x ∈ S)
    (d : Disjoint (LinearMap.range E) (LinearMap.ker F)) :
    Disjoint (LinearMap.range (E.restrict he)) (LinearMap.ker (F.restrict hf)) := by
  apply Submodule.disjoint_def.mpr
  rintro x ⟨y, rfl⟩ hk
  apply Subtype.ext
  exact Submodule.disjoint_def.mp d (E y) ⟨y, rfl⟩ (LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hk)))

theorem lift_cross_split (V : Type*) [AddCommGroup V] [Module ℂ V] (E F : Module.End ℂ V)
    (S : Submodule ℂ V) (he : ∀ x ∈ S, E x ∈ S) (hf : ∀ x ∈ S, F x ∈ S)
    (d : LinearMap.range (E.restrict he) ⊔ LinearMap.ker (F.restrict hf) = ⊤) :
    S ≤ S.map E ⊔ LinearMap.ker F := by
  intro v hv
  have hv' : (⟨v, hv⟩ : S) ∈ LinearMap.range (E.restrict he) ⊔ LinearMap.ker (F.restrict hf) := by
    rw [d]
    exact Submodule.mem_top
  obtain ⟨a, ha, k, hk, h⟩ := Submodule.mem_sup.mp hv'
  obtain ⟨w, rfl⟩ := ha
  refine Submodule.mem_sup.mpr ⟨E w, ?_, k.val, ?_, ?_⟩
  · exact ⟨w, w.prop, rfl⟩
  · exact LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hk))
  · exact congrArg Subtype.val h

theorem pieces_mono [LieAlgebra ℂ L] (h e : L) (K : Submodule ℂ L) {n m : ℕ} (hn : n ≤ m) :
    pieces h e K n ≤ pieces h e K m := by
  unfold pieces
  apply Submodule.span_mono
  rintro v ⟨hk, he, j, hj, hw⟩
  exact ⟨hk, he, j, lt_of_lt_of_le hj hn, hw⟩

theorem pieces_support [LieAlgebra ℂ L] {K : Submodule ℂ L} {n : ℕ} {x : L}
    (hx : x ∈ pieces h e K n) :
    x ∈ K ∧ ⁅e, x⁆ = 0 := by
  unfold pieces at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hx.1, hx.2.1⟩
  | zero => exact ⟨K.zero_mem, lie_zero e⟩
  | add x y _ _ ihx ihy =>
    exact ⟨K.add_mem ihx.1 ihy.1, by rw [lie_add, ihx.2, ihy.2, add_zero]⟩
  | smul a x _ ih =>
    exact ⟨K.smul_mem a ih.1, by rw [lie_smul, ih.2, smul_zero]⟩

theorem pieces_weights [LieAlgebra ℂ L] (h e : L) (K : Submodule ℂ L) (n : ℕ) :
    pieces h e K n ≤ Submodule.span ℂ (weights h) := by
  unfold pieces
  apply Submodule.span_mono
  intro x hx
  rcases hx with ⟨hxK, hex, j, hjn, hw⟩
  exact ⟨(j : ℂ), hw⟩

theorem pieces_positive [LieAlgebra ℂ L] (h e : L) (K : Submodule ℂ L) (n : ℕ)
    (hz : ∀ x ∈ K, ⁅e, x⁆ = 0 → ⁅h, x⁆ = 0 → x = 0) :
    pieces h e K n ≤ Submodule.span ℂ (positive h) := by
  unfold pieces
  apply Submodule.span_le.mpr
  rintro x ⟨hk, he, j, hj, hw⟩
  by_cases h0 : j = 0
  · subst j
    simp only [Nat.cast_zero, zero_smul] at hw
    rw [hz x hk he hw]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨j, Nat.pos_of_ne_zero h0, hw⟩

/-- The shifted neutral operator is surjective on the span of strictly lower weights. -/
theorem solve_shift [LieAlgebra ℂ L] {K : Submodule ℂ L} {n : ℕ} {y : L}
    (hy : y ∈ pieces h e K n) :
    ∃ z ∈ pieces h e K n, ⁅h, z⁆ - (n : ℂ) • z = y := by
  unfold pieces at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    have hx' : x ∈ pieces h e K n := Submodule.subset_span hx
    obtain ⟨_, _, j, hj, hw⟩ := hx
    let d : ℂ := (j : ℂ) - (n : ℂ)
    have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj.ne)
    refine ⟨d⁻¹ • x, (pieces h e K n).smul_mem _ hx', ?_⟩
    rw [lie_smul, hw, smul_comm (n : ℂ) d⁻¹ x, ← smul_sub, ← sub_smul]
    exact inv_smul_smul₀ hd x
  | zero =>
    exact ⟨0, (pieces h e K n).zero_mem, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨u, hu, rfl⟩ := ihx
    obtain ⟨v, hv, rfl⟩ := ihy
    refine ⟨u + v, (pieces h e K n).add_mem hu hv, ?_⟩
    rw [lie_add, smul_add, add_sub_add_comm]
  | smul a x _ ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    refine ⟨a • u, (pieces h e K n).smul_mem a hu, ?_⟩
    rw [lie_smul, smul_comm (n : ℂ) a u, ← smul_sub]

/-- The span of the weight spaces is stable under the adjoint action of a weight vector. -/
theorem weight_action [LieAlgebra ℂ L] {x : L} {a : ℂ} (hx : ⁅h, x⁆ = a • x) {v : L}
    (hv : v ∈ Submodule.span ℂ (weights h)) :
    ⁅x, v⁆ ∈ Submodule.span ℂ (weights h) := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hy⟩ := hy
    apply Submodule.subset_span
    exact ⟨a + b, by rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul]⟩
  | zero =>
    rw [lie_zero]
    exact Submodule.zero_mem _
  | add y z _ _ ihy ihz =>
    rw [lie_add]
    exact Submodule.add_mem _ ihy ihz
  | smul c y _ ih =>
    rw [lie_smul]
    exact Submodule.smul_mem _ c ih

theorem zero_span (L : Type*) [LieRing L] [LieAlgebra ℂ L] :
    Submodule.span ℂ (weights (0 : L)) = ⊤ := by
  apply eq_top_iff.mpr
  intro v _
  apply Submodule.subset_span
  exact ⟨(0 : ℂ), by simp⟩

/-- Lie automorphisms preserve both nonzero triples and the degenerate triple. -/
theorem triple_transport [LieAlgebra ℂ L] (A : L ≃ₗ[ℂ] L) (ha : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆)
    (t : Triple h e f) :
    Triple (A h) (A e) (A f) := by
  rcases t with ht | ⟨h0, e0, f0⟩
  · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
    · intro hA
      apply ht.h_ne_zero
      apply A.injective
      simpa using hA
    · rw [← ha, ht.lie_e_f]
    · rw [← ha, ht.lie_h_e_nsmul, map_nsmul]
    · rw [← ha, ht.lie_h_f_nsmul, map_neg, map_nsmul]
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [h0, map_zero]
    · rw [e0, map_zero]
    · rw [f0, map_zero]

theorem zero_orbit [LieAlgebra ℂ L] (t : Triple h e f) (he : e = 0) :
    h = 0 ∧ f = 0 := by
  rcases t with ht | ⟨hh, _, hf⟩
  · exact (ht.e_ne_zero he).elim
  · exact ⟨hh, hf⟩

end BMSZ.Counting.Analytic

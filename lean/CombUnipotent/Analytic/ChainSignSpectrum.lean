import CombUnipotent.Analytic.ChainSlices
import CombUnipotent.Analytic.ChainSignCounts

/-! # The sign eigenspaces and their functoriality -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical

theorem chain_slice_member {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (i :
    ℕ) (s : ℂ) (x : Fin (i+1) → H i) :
    x ∈ chainSlice H i s ↔ (-1 : ℂ)^i • x = s • x := by
  by_cases h : (-1 : ℂ) ^ i = s
  · simp [chainSlice, h]
  · have hne : (-1 : ℂ) ^ i - s ≠ 0 := sub_ne_zero.mpr h
    simp only [chainSlice, if_neg h, Submodule.mem_bot]
    constructor
    · rintro rfl
      simp
    · intro heq
      have hsub : ((-1 : ℂ) ^ i - s) • x = 0 := by
        rw [sub_smul, heq, sub_self]
      have hx0 : x = 0 := by
        funext j
        have hj : ((-1 : ℂ) ^ i - s) • x j = 0 := by
          simpa using congrFun hsub j
        rcases smul_eq_zero.mp hj with hzero | hxj
        · exact (hne hzero).elim
        · simpa using hxj
      exact hx0

theorem chain_slice_injective {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m
    : ℕ) (s : ℂ) :
    Function.Injective (chainSliceIn H m s) := by
  intro x y h
  funext i
  apply Subtype.ext
  exact congrFun h i

theorem chain_slice_range {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m :
    ℕ) (s : ℂ) (x : ChainSpace H m) :
    x ∈ LinearMap.range (chainSliceIn H m s) ↔ ∀ i : Fin m, x i ∈ chainSlice H i.val s := by
  constructor
  · rintro ⟨y, rfl⟩
    exact fun i => (y i).property
  · intro h
    exact ⟨fun i => ⟨x i, h i⟩, rfl⟩

theorem chain_sign_eigen_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m
    : ℕ) (s : ℂ) (x : ChainSpace H m) :
    x ∈ Module.End.eigenspace (chainSign H m) s ↔ ∀ i : Fin m, (-1 : ℂ)^i.val ≠ s → x i = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro hx i hne
    have hi := congrFun hx i
    change (-1 : ℂ) ^ i.val • x i = s • x i at hi
    by_contra hxi
    have hsmul : ((-1 : ℂ) ^ i.val - s) • x i = 0 := by
      rw [sub_smul, hi, sub_self]
    rcases smul_eq_zero.mp hsmul with hscalar | hvector
    · exact hne (sub_eq_zero.mp hscalar)
    · exact hxi hvector
  · intro hx
    funext i
    change (-1 : ℂ) ^ i.val • x i = s • x i
    by_cases hsign : (-1 : ℂ) ^ i.val = s
    · rw [hsign]
    · rw [hx i hsign, smul_zero, smul_zero]

theorem chain_sign_eigen_range {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V)
    (m : ℕ) (s : ℂ) :
    LinearMap.range (chainSliceIn H m s) = Module.End.eigenspace (chainSign H m) s := by
  have hrow : ∀ (i : ℕ) (x : Fin (i + 1) → H i),
      x ∈ chainSlice H i s ↔ (-1 : ℂ) ^ i • x = s • x := by
    intro i x
    by_cases hsign : (-1 : ℂ) ^ i = s
    · simp [chainSlice, hsign]
    · constructor
      · intro hx
        have hx0 : x = 0 := by
          simpa [chainSlice, hsign] using hx
        simp [hx0]
      · intro heq
        have hsub : ((-1 : ℂ) ^ i - s) • x = 0 := by
          rw [sub_smul, heq, sub_self]
        have hcoeff : (-1 : ℂ) ^ i - s ≠ 0 := sub_ne_zero.mpr hsign
        have hx0 : x = 0 := (smul_eq_zero.mp hsub).resolve_left hcoeff
        simpa [chainSlice, hsign] using hx0
  apply Submodule.ext
  intro z
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨y, rfl⟩
    funext i
    change (-1 : ℂ) ^ i.val • (y i).val = s • (y i).val
    exact (hrow i.val (y i).val).mp (y i).property
  · intro h
    refine ⟨fun i => ⟨z i, (hrow i.val (z i)).mpr ?_⟩, ?_⟩
    · have hi := congrFun h i
      change (-1 : ℂ) ^ i.val • z i = s • z i at hi
      exact hi
    · funext i
      rfl

theorem chain_eigenspace_transport {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*}
    [AddCommGroup W] [Module ℂ W] (A : V ≃ₗ[ℂ] W) {X : Module.End ℂ V} {Y : Module.End ℂ W} (h : ∀
    v, Y (A v) = A (X v)) (s : ℂ) :
    (Module.End.eigenspace X s).map A.toLinearMap = Module.End.eigenspace Y s := by
  apply Submodule.ext
  intro y
  constructor
  · intro hy
    rcases Submodule.mem_map.mp hy with ⟨v, hv, hvy⟩
    rw [Module.End.mem_eigenspace_iff]
    have hxv : X v = s • v := Module.End.mem_eigenspace_iff.mp hv
    rw [← hvy]
    change Y (A v) = s • A v
    calc
      Y (A v) = A (X v) := h v
      _ = A (s • v) := by rw [hxv]
      _ = s • A v := by simp
  · intro hy
    have hy' : Y y = s • y := Module.End.mem_eigenspace_iff.mp hy
    rcases A.surjective y with ⟨v, hvy⟩
    apply Submodule.mem_map.mpr
    refine ⟨v, ?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      apply A.injective
      calc
        A (X v) = Y (A v) := (h v).symm
        _ = Y y := by rw [hvy]
        _ = s • y := hy'
        _ = s • A v := by rw [← hvy]
        _ = A (s • v) := by simp
    · exact hvy

theorem chain_slice_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (H
    : ℕ → Submodule ℂ V) (i : ℕ) (s : ℂ) :
    finrank ℂ (chainSlice H i s) = if (-1 : ℂ)^i = s then (i+1) * finrank ℂ (H i) else 0 := by
  by_cases h : (-1 : ℂ) ^ i = s
  · have hs : chainSlice H i s = ⊤ := by
      unfold chainSlice
      exact if_pos h
    rw [hs, finrank_top, Module.finrank_pi_fintype, if_pos h]
    simp [Finset.sum_const, smul_eq_mul]
  · have hs : chainSlice H i s = ⊥ := by
      unfold chainSlice
      exact if_neg h
    rw [hs, finrank_bot, if_neg h]

theorem chain_slice_count {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H : ℕ
    → Submodule ℂ V} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ finrank ℂ V = 0) (s
    : ℂ) :
    finrank ℂ (∀ i : Fin (finrank ℂ V), chainSlice H i.val s) = chainSignSize T s := by
  rw [Module.finrank_pi_fintype]
  unfold chainSignSize
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => if (-1 : ℂ) ^ i = s then (i + 1) * chainCount T i else 0)
    (finrank ℂ V)]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : (-1 : ℂ) ^ i.val = s
  · have hs : chainSlice H i.val s = ⊤ := by
      unfold chainSlice
      exact if_pos h
    rw [hs, finrank_top, Module.finrank_pi_fintype, if_pos h, chain_count_head hh i.val]
    simp [Finset.sum_const, smul_eq_mul]
  · have hs : chainSlice H i.val s = ⊥ := by
      unfold chainSlice
      exact if_neg h
    rw [hs, finrank_bot, if_neg h]

theorem chain_eigenspace_conjugate_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*}
    [AddCommGroup W] [Module ℂ W] (A : V ≃ₗ[ℂ] W) {X : Module.End ℂ V} {Y : Module.End ℂ W} (h : ∀
    v, Y (A v) = A (X v)) (s : ℂ) :
    finrank ℂ (Module.End.eigenspace Y s) = finrank ℂ (Module.End.eigenspace X s) := by
  have hmap : (Module.End.eigenspace X s).map A.toLinearMap =
      Module.End.eigenspace Y s := by
    apply Submodule.ext
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      have hx' : X x = s • x := Module.End.mem_eigenspace_iff.mp hx
      apply Module.End.mem_eigenspace_iff.mpr
      change Y (A x) = s • A x
      rw [h x, hx', map_smul]
    · intro hy
      obtain ⟨x, rfl⟩ := A.surjective y
      have hy' : Y (A x) = s • A x := Module.End.mem_eigenspace_iff.mp hy
      apply Submodule.mem_map.mpr
      refine ⟨x, ?_, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      apply A.injective
      rw [← h x, map_smul]
      exact hy'
  rw [← hmap]
  exact A.finrank_map_eq _

end BMSZ.Counting.Analytic

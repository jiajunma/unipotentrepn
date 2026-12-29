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

end BMSZ.Counting.Analytic

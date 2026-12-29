import CombUnipotent.Orbit.NeutralTriple
import CombUnipotent.Orbit.Rank

/-! # The one-string kernel, image and extremal vectors -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit BMSZ.Orbit.StringSpace LinearMap Module

theorem chain_shift_kernel_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) (x : Fin (n+1) →
    V) :
    x ∈ ker (shift n) ↔ ∀ i : Fin n, x i.succ = 0 := by
  constructor
  · intro hx
    change shift n x = 0 at hx
    intro i
    simpa using congrFun hx i.castSucc
  · intro hx
    change shift n x = 0
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simpa using hx i

theorem chain_shift_kernel_head {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) {x : Fin (n+1) →
    V} (hx : x ∈ ker (shift n)) :
    x = slot 0 (x 0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [slot]
  · have h := congrFun (mem_ker.mp hx) j.castSucc
    simpa [slot] using h

theorem chain_shift_range_last {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) (x : Fin (n+1) →
    V) :
    x ∈ LinearMap.range (shift n) ↔ x (Fin.last n) = 0 := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h
    rw [← hy]
    simp
  · intro hx
    let z : Fin (n + 1) → V :=
      Fin.cases (motive := fun _ ↦ V) 0 (fun i : Fin n ↦ x i.castSucc)
    refine ⟨z, ?_⟩
    funext i
    refine Fin.lastCases (motive := fun i ↦ shift n z i = x i) ?_ (fun j ↦ ?_) i
    · simp [hx]
    · simp [z]

theorem chain_shift_image_complement {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) (x : Fin
    (n+1) → V) :
    x - slot (Fin.last n) (x (Fin.last n)) ∈ LinearMap.range (shift n) := by
  refine ⟨Fin.cases (motive := fun _ ↦ V) 0 (fun i : Fin n ↦ x i.castSucc), ?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [slot]
  · simp [slot, Fin.castSucc_ne_last, (Fin.castSucc_ne_last j).symm]

theorem chain_shift_last_disjoint {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    Disjoint (LinearMap.range (shift (V := V) n)) (LinearMap.range (slot (Fin.last n) (V := V)))
      := by
  rw [Submodule.disjoint_def]
  rintro y ⟨x, rfl⟩ ⟨v, hv⟩
  have hv0 : v = 0 := by
    have h := congrFun hv (Fin.last n)
    simpa [slot] using h
  rw [← hv, hv0]
  simp [slot]

theorem chain_shift_end_rank (n : ℕ) :
    (shift (V := ℂ) n) ^ n ≠ 0 := by
  intro h
  have h' := DFunLike.congr_fun h (slot (Fin.last n) (1 : ℂ))
  rw [StringSpace.ends n (1 : ℂ)] at h'
  have h'' := congrFun h' (0 : Fin (n + 1))
  simp [slot] at h''

theorem chain_shift_kernel_dimension (n : ℕ) :
    finrank ℂ (ker (shift (V := ℂ) n)) = 1 := by
  classical
  have hslot : Function.Injective (slot (V := ℂ) (0 : Fin (n + 1))) := by
    intro a b hab
    have h := congrArg (fun f : Fin (n + 1) → ℂ => f 0) hab
    simpa [slot] using h
  have hker : ker (shift (V := ℂ) n) =
      LinearMap.range (slot (V := ℂ) (0 : Fin (n + 1))) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      refine ⟨x 0, ?_⟩
      apply funext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [slot]
      · have h := congrArg (fun g : Fin (n + 1) → ℂ => g j.castSucc) hx
        have hxj : x j.succ = 0 := by
          simpa using h
        simp [slot, hxj]
    · intro y hy
      obtain ⟨v, rfl⟩ := hy
      rw [LinearMap.mem_ker]
      exact StringSpace.first v
  rw [hker, LinearMap.finrank_range_of_inj hslot, Module.finrank_self]

theorem chain_shift_span {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) (x : Fin (n+1) → V) :
    ∃ y : Fin (n+1) → V, shift n y + slot (Fin.last n) (x (Fin.last n)) = x := by
  classical
  refine ⟨Fin.cases (0 : V) (fun i : Fin n => x i.castSucc), ?_⟩
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [slot]
  · simp [slot, Fin.castSucc_ne_last]

theorem chain_shift_eigenvector (n : ℕ) (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (hz : shift n x = 0) :
    x 0 ≠ 0 := by
  intro h
  apply hx
  funext i
  refine Fin.cases h (fun j => ?_) i
  simpa using congrFun hz j.castSucc

theorem chain_shift_kernel_range {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    ker (shift (V := V) n) = LinearMap.range (slot (0 : Fin (n+1)) (V := V)) := by
  apply Submodule.ext
  intro x
  constructor
  · intro hx
    refine ⟨x 0, ?_⟩
    funext j
    cases j using Fin.cases with
    | zero => simp [slot]
    | succ i =>
      have h := congrFun (mem_ker.mp hx) i.castSucc
      have hxj : x i.succ = 0 := by simpa using h
      simp [slot, hxj]
  · rintro ⟨v, rfl⟩
    exact mem_ker.mpr (StringSpace.first v)

end BMSZ.Counting.Analytic

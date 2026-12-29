import CombUnipotent.Analytic.ChainSpace

/-! # The boundary obstruction to extending the shift on one string -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem chain_row_step {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W]
    [Module ℂ W] (U : Module.End ℂ W) (g : V →ₗ[ℂ] W) {n : ℕ} (i : Fin n) (v : V) :
    U (chainRow U g n (slot i.succ v)) = chainRow U g n (shift n (slot i.succ v)) := by
  rw [StringSpace.lower i v]
  change U (chainRow U g n (Pi.single i.succ v)) =
    chainRow U g n (Pi.single i.castSucc v)
  simp only [chainRow, LinearMap.lsum_piSingle, LinearMap.comp_apply]
  rw [Fin.rev_succ, Fin.rev_castSucc]
  change U ((U ^ i.rev.val) (g v)) = (U ^ (i.rev.val + 1)) (g v)
  rw [pow_succ', Module.End.mul_apply]

theorem chain_row_intertwines {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup
    W] [Module ℂ W] (U : Module.End ℂ W) (g : V →ₗ[ℂ] W) {n : ℕ} (hg : ∀ v, (U ^ (n+1)) (g v) = 0)
    (x : Fin (n+1) → V) :
    U (chainRow U g n x) = chainRow U g n (shift n x) := by
  have hchain (i : Fin (n + 1)) (v : V) :
      chainRow U g n (Pi.single i v) = (U ^ i.rev.val) (g v) := by
    change (LinearMap.lsum ℂ (fun _ : Fin (n + 1) ↦ V) ℂ
      (fun j : Fin (n + 1) ↦ (U ^ j.rev.val).comp g)) (Pi.single i v) = _
    simp only [LinearMap.lsum_piSingle, LinearMap.comp_apply]
  have hpow (m : ℕ) (v : V) :
      U ((U ^ m) (g v)) = (U ^ (m + 1)) (g v) := by
    exact (congrArg (fun f : Module.End ℂ W => f (g v)) (pow_succ' U m)).symm
  have hmap : U.comp (chainRow U g n) =
      (chainRow U g n).comp (shift n) := by
    apply LinearMap.pi_ext
    intro i v
    change U (chainRow U g n (Pi.single i v)) =
      chainRow U g n (shift n (Pi.single i v))
    refine Fin.cases ?_ (fun j => ?_) i
    · have hshift : shift n (Pi.single (0 : Fin (n + 1)) v) = 0 := by
        change shift n (slot (0 : Fin (n + 1)) v) = 0
        exact StringSpace.first v
      have hrev : (0 : Fin (n + 1)).rev.val = n := by
        simp [Fin.rev_zero]
      rw [hshift, map_zero]
      simp only [hchain]
      rw [hrev]
      exact (hpow n v).trans (hg v)
    · have hshift : shift n (Pi.single j.succ v) =
          Pi.single j.castSucc v := by
        change shift n (slot j.succ v) = slot j.castSucc v
        exact StringSpace.lower j v
      have hrev_left : (j.succ).rev.val = j.rev.val := by
        simp [Fin.rev_succ]
      have hrev_right : (j.castSucc).rev.val = j.rev.val + 1 := by
        simp [Fin.rev_castSucc]
      rw [hshift]
      simp only [hchain]
      rw [hrev_left, hrev_right]
      exact hpow j.rev.val v
  have hx := congrArg (fun f : (Fin (n + 1) → V) →ₗ[ℂ] W => f x) hmap
  simpa only [LinearMap.comp_apply] using hx

theorem chain_shift_top_power {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) (v : V) (i : Fin
    (n+1)) :
    (shift n ^ i.rev.val) (slot (Fin.last n) v) = slot i v := by
  refine Fin.reverseInduction (motive := fun j : Fin (n + 1) =>
    (shift n ^ j.rev.val) (slot (Fin.last n) v) = slot j v) ?_ ?_ i
  · simp
  · intro j ih
    have hrev : (j.castSucc).rev.val = (j.succ).rev.val + 1 := by
      simp [Fin.rev_castSucc, Fin.rev_succ]
    rw [hrev, pow_succ', Module.End.mul_apply, ih]
    exact StringSpace.lower j v

theorem chain_shift_nilindex {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    (shift (V := V) n) ^ (n+1) = 0 := by
  apply LinearMap.pi_ext
  intro i v
  simp only [LinearMap.zero_apply]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (show i.val + 1 ≤ n + 1 from Nat.succ_le_of_lt i.isLt)
  have hk' : n + 1 = k + (i.val + 1) := by
    calc
      n + 1 = (i.val + 1) + k := hk
      _ = k + (i.val + 1) := Nat.add_comm _ _
  have hinner :
      (shift (V := V) n) ((shift (V := V) n ^ i.val) (Pi.single i v)) = 0 := by
    refine Eq.trans (congrArg (shift (V := V) n)
      (StringSpace.endpoint v i.val (Nat.le_of_lt_succ i.isLt))) ?_
    simpa using StringSpace.first v
  have hinner_pow :
      (shift (V := V) n ^ (i.val + 1)) (Pi.single i v) = 0 := by
    rw [pow_succ', Module.End.mul_apply]
    exact hinner
  have hpow :
      shift (V := V) n ^ (n + 1) =
        shift (V := V) n ^ k * shift (V := V) n ^ (i.val + 1) := by
    calc
      shift (V := V) n ^ (n + 1) =
          shift (V := V) n ^ (k + (i.val + 1)) :=
        congrArg (fun m : ℕ => shift (V := V) n ^ m) hk'
      _ = shift (V := V) n ^ k * shift (V := V) n ^ (i.val + 1) :=
        pow_add _ _ _
  rw [hpow, Module.End.mul_apply, hinner_pow]
  exact map_zero _

theorem chain_shift_full_bound {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V}
    {m : ℕ} (ht : ∀ i : Fin m, (shift (V := H i.val) i.val) ^ (i.val+1) = 0) :
    chainShift H m ^ m = 0 := by
  have hpow : ∀ (k : ℕ) (x) (i : Fin m),
      ((chainShift H m ^ k) x) i =
        (shift (V := H i.val) i.val ^ k) (x i) := by
    intro k
    induction k with
    | zero =>
        intro x i
        simp
    | succ k ih =>
        intro x i
        rw [pow_succ' (chainShift H m) k, Module.End.mul_apply]
        change (shift (V := H i.val) i.val)
          (((chainShift H m ^ k) x) i) = _
        rw [ih x i]
        rw [pow_succ' (shift (V := H i.val) i.val) k,
          Module.End.mul_apply]
  apply LinearMap.ext
  intro x
  apply funext
  intro i
  change ((chainShift H m ^ m) x) i = 0
  rw [hpow m x i]
  simp only [pow_eq_zero_of_le i.isLt (ht i), LinearMap.zero_apply]

theorem chain_row_bottom_defect {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*}
    [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : V →ₗ[ℂ] W) {n : ℕ} (v : V) :
    U (chainRow U g n (slot 0 v)) - chainRow U g n (shift n (slot 0 v)) = (U ^ (n + 1)) (g v) := by
  rw [StringSpace.first v, map_zero, sub_zero]
  change U (chainRow U g n (Pi.single (0 : Fin (n + 1)) v)) = _
  rw [chainRow, LinearMap.lsum_piSingle, LinearMap.comp_apply, Fin.rev_zero,
    Fin.val_last, pow_succ', Module.End.mul_apply]

theorem chain_row_forces_kernel {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*}
    [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : V →ₗ[ℂ] W) {n : ℕ} (h : ∀ x, U
    (chainRow U g n x) = chainRow U g n (shift n x)) :
    LinearMap.range g ≤ ker (U ^ (n + 1)) := by
  rintro _ ⟨v, rfl⟩
  apply LinearMap.mem_ker.mpr
  have h0 := h (slot (0 : Fin (n + 1)) v)
  rw [StringSpace.first v, map_zero] at h0
  change U (chainRow U g n (Pi.single (0 : Fin (n + 1)) v)) = 0 at h0
  rw [chainRow, LinearMap.lsum_piSingle, LinearMap.comp_apply, Fin.rev_zero,
    Fin.val_last] at h0
  rw [pow_succ', Module.End.mul_apply]
  exact h0

theorem chain_row_determined {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup
    W] [Module ℂ W] (U : Module.End ℂ W) (g : V →ₗ[ℂ] W) {n : ℕ} (A : (Fin (n+1) → V) →ₗ[ℂ] W) (ha
    : ∀ x, U (A x) = A (shift n x)) (head : ∀ v, A (slot (Fin.last n) v) = g v) :
    A = chainRow U g n := by
  apply LinearMap.pi_ext
  intro i v
  change A (slot i v) = chainRow U g n (Pi.single i v)
  rw [chainRow, LinearMap.lsum_piSingle, LinearMap.comp_apply]
  refine Fin.reverseInduction
    (motive := fun j : Fin (n + 1) ↦
      A (slot j v) = (U ^ j.rev.val) (g v)) ?_ ?_ i
  · simp [head]
  · intro j ih
    rw [← StringSpace.lower j v, ← ha, ih, Fin.rev_castSucc, Fin.rev_succ,
      Fin.val_succ, Fin.val_castSucc, pow_succ', Module.End.mul_apply]

end BMSZ.Counting.Analytic

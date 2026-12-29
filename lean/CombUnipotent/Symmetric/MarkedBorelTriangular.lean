import CombUnipotent.Symmetric.MarkedMatrixUnit

/-! # Triangular endomorphisms and the ideals given by distance above the diagonal -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) (a : Equiv.Perm (Fin n))

def Above (r : ℕ) (f : End K V) : Prop :=
  ∀ i j, (a j).val < (a i).val + r → entry B f i j = 0

theorem above_zero (r : ℕ) : Above B a r 0 :=
  fun i j _ ↦ entry_zero B i j

variable {B a} {r s : ℕ} {f g : End K V}

theorem Above.add (hf : Above B a r f) (hg : Above B a r g) : Above B a r (f + g) := by
  intro i j h
  rw [entry_add, hf i j h, hg i j h, add_zero]

theorem Above.sub (hf : Above B a r f) (hg : Above B a r g) : Above B a r (f - g) := by
  intro i j h
  rw [entry_sub, hf i j h, hg i j h, sub_zero]

theorem Above.smul (hf : Above B a r f) (c : K) : Above B a r (c • f) := by
  intro i j h
  rw [entry_smul, hf i j h, mul_zero]

theorem Above.weaken (hf : Above B a r f) (h : s ≤ r) : Above B a s f :=
  fun i j hij ↦ hf i j (by omega)

theorem Above.mul (hf : Above B a r f) (hg : Above B a s g) : Above B a (r + s) (f * g) := by
  intro i j h
  rw [entry_mul]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : (a k).val < (a i).val + r
  · rw [hf i k hk, zero_mul]
  · rw [hg k j (by omega), mul_zero]

theorem Above.lie (hf : Above B a r f) (hg : Above B a s g) : Above B a (r + s) ⁅f, g⁆ := by
  rw [Ring.lie_def]
  exact (hf.mul hg).sub ((hg.mul hf).weaken (by omega))

theorem Above.diag_mul (hf : Above B a 0 f) (hg : Above B a 0 g) (i : Fin n) :
    entry B (f * g) i i = entry B f i i * entry B g i i := by
  rw [entry_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro k _ hk
  rcases lt_or_gt_of_ne (show (a k).val ≠ (a i).val from
    fun e ↦ hk (a.injective (Fin.ext e))) with h|h
  · rw [hf i k h, zero_mul]
  · rw [hg k i h, mul_zero]

theorem Above.lie_succ (hf : Above B a r f) (hg : Above B a r g) :
    Above B a (r + 1) ⁅f, g⁆ := by
  by_cases hr : r = 0
  · subst r
    intro i j h
    by_cases hij : (a j).val < (a i).val
    · exact (hf.lie hg) i j hij
    have he : i = j := a.injective (Fin.ext (by omega))
    subst j
    rw [entry_lie, hf.diag_mul hg, hg.diag_mul hf, mul_comm, sub_self]
  · exact (hf.lie hg).weaken (by omega)

variable (B a)

def triangular : LieSubalgebra K (End K V) where
  carrier := {f | Above B a 0 f}
  zero_mem' := above_zero B a _
  add_mem' := Above.add
  smul_mem' c _ h := Above.smul h c
  lie_mem' := Above.lie

theorem mem_triangular (f : End K V) :
    f ∈ triangular B a ↔ ∀ i j, a j < a i → entry B f i j = 0 := Iff.rfl

def height (r : ℕ) : LieIdeal K (triangular B a) where
  carrier := {f | Above B a r f.val}
  zero_mem' := above_zero B a _
  add_mem' := fun h k ↦ Above.add h k
  smul_mem' c _ h := Above.smul h c
  lie_mem := by
    intro f g hg
    exact ((show Above B a 0 f.val from f.property).lie
      (show Above B a r g.val from hg)).weaken (by omega)

theorem mem_height (r : ℕ) (f : triangular B a) :
    f ∈ height B a r ↔ Above B a r f.val := Iff.rfl

end BMSZ.Counting.Symmetric.Marked.Cartan

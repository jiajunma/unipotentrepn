import CombUnipotent.Theory.GoodUnitaryFairParabolic
import CombUnipotent.Theory.GoodUnitaryFairEnumeration

/-! # Opposite signs in the adjacent blocks of a unitary parabolic -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair.Blocks

open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock Matrix
open scoped Classical

variable {pq : Signs} (B : Blocks pq)

/-- The signs in the next column have predecessors with opposite signs. -/
def Alternates : Prop :=
  ∀ i j : B.Index, i.val + 1 = j.val →
    (B.part j).1 ≤ (B.part i).2 ∧ (B.part j).2 ≤ (B.part i).1

private theorem consecutive (E : SYD) (k : ℕ) (h : k + 1 < (columns E).length) :
    ((columns E)[k+1]).1 ≤ ((columns E)[k]).2 ∧
    ((columns E)[k+1]).2 ≤ ((columns E)[k]).1 := by
  induction E generalizing k with
  | nil => simp [columns] at h
  | cons a E ih =>
    cases k with
    | zero =>
      cases E with
      | nil => simp [columns] at h
      | cons b E =>
        simp only [columns,List.getElem_cons_zero,List.getElem_cons_succ,SYD.fc]
        omega
    | succ k =>
      have hk : k + 1 < (columns E).length := by simpa [columns] using h
      exact ih k hk

theorem ordered_alternates (t : PUP) (o : Labels t) : (ordered t o).Alternates := by
  intro i j h
  have hj : i.val + 1 < (columns o.val.val).length := h.symm ▸ j.isLt
  have hj' : j = ⟨i.val + 1,hj⟩ := Fin.ext h.symm
  subst j
  exact consecutive o.val.val i.val hj

/-- Every proper block coarsening must join two different signs. -/
theorem no_compact_merge (h : B.Alternates) (i j : B.Index) (hij : i < j) :
    ∃ k : B.Index, i < k ∧ k ≤ j ∧
      (0 < (B.part i).1 ∧ 0 < (B.part k).2 ∨
       0 < (B.part i).2 ∧ 0 < (B.part k).1) := by
  let k : B.Index := ⟨i.val + 1, lt_of_le_of_lt (Fin.lt_def.mp hij) j.isLt⟩
  have e := h i k rfl
  have hp := B.d_pos k
  unfold d dimension at hp
  exact ⟨k,Fin.lt_def.mpr (Nat.lt_succ_self _),Fin.le_def.mpr hij,by omega⟩

/-- A real Richardson element can be chosen as a partial permutation.
The row and column indices have consecutive blocks and opposite signs. -/
def Link (i j : B.Axes) : Prop :=
  i.1.val + 1 = j.1.val ∧
    match i.2, j.2 with
    | .inl a, .inr b => a.val = b.val
    | .inr a, .inl b => a.val = b.val
    | _, _ => False

theorem link_unique (i j k : B.Axes) (hj : B.Link i j) (hk : B.Link i k) : j = k := by
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  rcases k with ⟨k,z⟩
  have e : j = k := Fin.ext (hj.1.symm.trans hk.1)
  subst k
  cases x <;> cases y <;> cases z <;> simp [Link] at hj hk ⊢ <;> omega

theorem link_exists (h : B.Alternates) (j : B.Axes) (hj : 0 < j.1.val) :
    ∃ i, B.Link i j := by
  rcases j with ⟨j,x⟩
  change 0 < j.val at hj
  let i : B.Index := ⟨j.val - 1, by omega⟩
  have e : i.val + 1 = j.val := Nat.sub_add_cancel hj
  have ht := h i j e
  cases x with
  | inl a => exact ⟨⟨i,.inr ⟨a.val,a.isLt.trans_le ht.1⟩⟩,e,rfl⟩
  | inr a => exact ⟨⟨i,.inl ⟨a.val,a.isLt.trans_le ht.2⟩⟩,e,rfl⟩

def shift : B.Endomorphisms := Matrix.of fun i j ↦ if B.Link i j then 1 else 0

theorem shift_strict : B.shift ∈ B.band 1 := by
  intro i j h
  exact ite_eq_right (fun e : B.Link i j ↦ h.ne e.1.symm)

theorem shift_odd : B.cartan B.shift = -B.shift := by
  ext i j
  rw [cartan_apply,Matrix.neg_apply,shift,Matrix.of_apply]
  split
  · rename_i h
    rcases i with ⟨i,x⟩
    rcases j with ⟨j,y⟩
    cases x <;> cases y <;> simp [Link,Covariant.sign] at h ⊢
  · simp

theorem unit_row (h : B.Alternates) (n : ℕ) (j : B.Axes) (hj : n ≤ j.1.val) :
    ∃ i : B.Axes, ∀ k, (B.shift ^ n) i k = if k = j then 1 else 0 := by
  induction n generalizing j with
  | zero =>
    refine ⟨j,fun k ↦ ?_⟩
    simp only [pow_zero, Matrix.one_apply, eq_comm]
  | succ n ih =>
    obtain ⟨w,hw⟩ := B.link_exists h j (by omega)
    have e := hw.1
    obtain ⟨i,hi⟩ := ih w (by omega)
    refine ⟨i,fun k ↦ ?_⟩
    rw [pow_succ,Matrix.mul_apply,Fintype.sum_eq_single w (fun t ht ↦ by
      rw [hi,ite_eq_right ht,zero_mul]),hi,ite_eq_left rfl,one_mul,shift,Matrix.of_apply]
    by_cases hk : k = j
    · subst k; simp [hw]
    exact (ite_eq_right (fun hz ↦ hk (B.link_unique w k j hz hw))).trans (ite_eq_right hk).symm

end BMSZ.Theory.GoodUnitary.Fair.Blocks

import CombUnipotent.Annihilator.PositiveCone

/-! # Elementary cancellation in the positive root partition function -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


/-- Positive root partitions omitting all roots already processed. -/
abbrev Partitions (l : List R.positive) (γ : B.Weight) :=
  {m : R.Exponents // R.total m = γ ∧ ∀ a ∈ l, m a = 0}

theorem finite_partitions (d : R.PositiveDirection) (l : List R.positive) (γ : B.Weight) :
    Finite (R.Partitions l γ) := by
  have := R.finite_exponents d γ
  exact Finite.of_injective (fun m : R.Partitions l γ ↦
    (⟨m.val,m.prop.1⟩ : {m // R.total m = γ})) fun _ _ e ↦
      Subtype.ext (congrArg (fun t : {m // R.total m = γ} ↦ t.val) e)

/-- Increase the exponent of one positive root. -/
def unitExp (a : R.positive) : R.Exponents := fun b ↦ if a = b then 1 else 0

theorem total_unit (a : R.positive) : R.total (R.unitExp a) = a.val := by
  simp [total,unitExp,ite_smul]

variable {a : R.positive} {l : List R.positive} {γ : B.Weight}

def combine (hna : a ∉ l) (γ : B.Weight) :
    R.Partitions (a::l) γ ⊕ R.Partitions l (γ-a.val) → R.Partitions l γ
  | .inl m => ⟨m.val,m.prop.1,fun b hb ↦ m.prop.2 b (List.mem_cons_of_mem a hb)⟩
  | .inr n => ⟨n.val + R.unitExp a,by rw [R.total_add,n.prop.1,R.total_unit,sub_add_cancel],
      fun b hb ↦ by
        have hne : a ≠ b := fun e ↦ hna (e.symm ▸ hb)
        simp [n.prop.2 b hb,unitExp,hne]⟩

theorem combine_injective (hna : a ∉ l) (γ : B.Weight) :
    Function.Injective (R.combine hna γ) := by
  have sep (m : R.Partitions (a::l) γ) (n : R.Partitions l (γ-a.val)) :
      R.combine hna γ (.inl m) ≠ R.combine hna γ (.inr n) := by
    intro h
    have he : m.val a = n.val a + R.unitExp a a := congrArg (fun t ↦ t.val a) h
    simp [m.prop.2 a List.mem_cons_self,unitExp] at he
  rintro (m|n) (p|q) e
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : R.Partitions l γ ↦ t.val) e))
  · exact (sep m q e).elim
  · exact (sep p n e.symm).elim
  · have he : n.val + R.unitExp a = q.val + R.unitExp a := congrArg Subtype.val e
    exact congrArg Sum.inr (Subtype.ext (add_right_cancel he))

theorem combine_surjective (hna : a ∉ l) (γ : B.Weight) :
    Function.Surjective (R.combine hna γ) := by
  intro m
  by_cases hz : m.val a = 0
  · refine ⟨.inl ⟨m.val,m.prop.1,?_⟩,rfl⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hz
    exact m.prop.2 b hb
  let n : R.Exponents := fun b ↦ m.val b - R.unitExp a b
  have e : n + R.unitExp a = m.val := by
    funext b
    change m.val b - R.unitExp a b + R.unitExp a b = m.val b
    apply Nat.sub_add_cancel
    by_cases he : a = b
    · subst b
      simpa [unitExp] using Nat.one_le_iff_ne_zero.mpr hz
    simp [unitExp,he]
  have ht := congrArg R.total e
  rw [R.total_add,R.total_unit,m.prop.1] at ht
  refine ⟨.inr ⟨n,eq_sub_iff_add_eq.mpr ht,?_⟩,Subtype.ext e⟩
  intro b hb
  simp [n,m.prop.2 b hb]

theorem partition_step (d : R.PositiveDirection) (hna : a ∉ l) (γ : B.Weight) :
    Nat.card (R.Partitions l γ) = Nat.card (R.Partitions (a::l) γ) +
      Nat.card (R.Partitions l (γ-a.val)) := by
  have := R.finite_partitions d (a::l) γ
  have := R.finite_partitions d l (γ-a.val)
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective (R.combine hna γ)
    ⟨R.combine_injective hna γ,R.combine_surjective hna γ⟩)).symm
end Flag.Roots
end BMSZ.Counting.Continuation.AV

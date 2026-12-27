import CombUnipotent.Analysis.IntegralMarkCharacterWeights

/-! # The actual determinant character twist in equation (9.17) -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Characters
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}

open _root_.ILS
variable {p q r l : ℕ}

theorem finite_factors (hg : Central C x g) (hx : x ∈ C.p) (hE : Fits C x E) (hn : x^l = 0)
    {s : Finset ℕ} (hs : Finset.range l ⊆ s) (p q : ℕ) :
    factor C g p q = ∏ n ∈ s, row C x g n 1 ^ weight E p q n 1 *
      row C x g n (-1) ^ weight E p q n (-1) := by
  rw [factor_product hg hx hn]
  refine Eq.trans ?_ (Finset.prod_subset hs ?_)
  · refine Finset.prod_congr rfl fun n _ ↦ ?_
    simp only [weight,ite_true,ite_eq_right (show (-1:ℂ) ≠ 1 by norm_num)]
    congr 1
    · split
      · rename_i hz; rw [row_empty hg hE (.inl rfl) hz,one_pow,one_pow]
      rfl
    split
    · rename_i hz; rw [row_empty hg hE (.inr rfl) hz,one_pow,one_pow]
    rfl
  intro n _ h
  have he : l ≤ n := Nat.le_of_not_lt (fun h' ↦ h (Finset.mem_range.mpr h'))
  simp only [weight,zero_width hE hn he,ite_true,pow_zero,one_mul]

variable {G : Type*} [Group G] {s : Cover G C} {η : G →* ℂ} {χ : G → ℂ}

def twist (s : Cover G C) (χ : G → ℂ) (p q : ℕ) (i : G) :=
  χ i * factor C (s.rep i) p q

def reading (R : Reading s x E η χ) (hd : C.d = 1) (hx : x ∈ C.p)
    (hE : Fits C x E) (hn : x^l = 0) (p q : ℕ) :
    Reading s x (E.twistBD ((-1)^p) ((-1)^q)) η (twist s χ p q) where
  support := R.support ∪ Finset.range l
  power n a := R.power n a + weight E p q n a
  zero n h a := by
    rw [Finset.mem_union,Finset.mem_range,not_or] at h
    simp [R.zero n h.1,weight,zero_width hE hn (Nat.le_of_not_lt h.2)]
  formula i hi := by
    let T := R.support ∪ Finset.range l
    have hf : χ i = η i * ∏ n ∈ T, row C x (s.rep i) n 1 ^ R.power n 1 *
        row C x (s.rep i) n (-1) ^ R.power n (-1) := by
      rw [R.formula i hi]
      congr 1
      exact Finset.prod_subset Finset.subset_union_left (fun j _ h ↦ by simp [R.zero j h])
    rw [twist,hf,finite_factors hi hx hE hn (s := T) Finset.subset_union_right,
      mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [zpow_add₀ (hi.row_ne n 1),zpow_add₀ (hi.row_ne n (-1)),zpow_natCast,zpow_natCast]
    exact mul_mul_mul_comm _ _ _ _
  marked n a he ha := by
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_natCast,R.marked n a he ha,
      marked_parity E p q n a (hd.symm.trans he)]

end BMSZ.ClassicalSpace.PolarOrbit.Characters

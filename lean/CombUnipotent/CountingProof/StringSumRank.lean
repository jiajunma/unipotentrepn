import CombUnipotent.CountingProof.StringPower

/-! # Power ranks on a finite family of summands

The image of each power projects isomorphically onto the product
of the images of that power on the summands. Only the rank formula requires finiteness of
the index set and the dimensions of the summands.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

open BMSZ.Orbit OrthogonalFamily

variable {ι : Type*} {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]

theorem sum_power (X : ∀ i, Module.End ℂ (M i)) (r : ℕ) (x : ∀ i, M i) (i : ι) :
    (sumMap X ^ r) x i = (X i ^ r) (x i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ' (X i), Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      comp_apply, comp_apply, OrthogonalFamily.sum_apply, ih]

def imageComponents (X : ∀ i, Module.End ℂ (M i)) (r : ℕ) :
    LinearMap.range (sumMap X ^ r) →ₗ[ℂ] ∀ i, LinearMap.range (X i ^ r) where
  toFun y i := ⟨y.val i, by
    obtain ⟨y, x, rfl⟩ := y
    exact ⟨x i, (sum_power X r x i).symm⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem imageComponents_bijective (X : ∀ i, Module.End ℂ (M i)) (r : ℕ) :
    Function.Bijective (imageComponents X r) := by
  constructor
  · intro u v he
    exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun he i))
  · intro y
    choose x hx using fun i ↦ (y i).property
    refine ⟨⟨(sumMap X ^ r) x, x, rfl⟩, ?_⟩
    funext i
    exact Subtype.ext ((sum_power X r x i).trans (hx i))

theorem sum_powerRank [Fintype ι] [∀ i, FiniteDimensional ℂ (M i)]
    (X : ∀ i, Module.End ℂ (M i)) (r : ℕ) :
    powerRank (sumMap X) r = ∑ i, powerRank (X i) r := by
  have e := LinearEquiv.ofBijective (imageComponents X r) (imageComponents_bijective X r)
  rw [powerRank, e.finrank_eq, Module.finrank_pi_fintype]
  rfl
end BMSZ.Counting.Neutral

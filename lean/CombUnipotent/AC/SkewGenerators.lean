import CombUnipotent.AC.PBWPoint
import CombUnipotent.Analysis.IntegralFockContract

/-! # Generators for classical skew algebras and the contraction identity -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {Q : ClassicalSpace V}

open Fock.Quantization

/-- The skew part of a rank-one tensor, without division by two. -/
def elementary (Q : ClassicalSpace V) (v w : V) : matrixLie Q :=
  ⟨(Q.B w).smulRight v - Q.ε • (Q.B v).smulRight w, by
    intro x y
    change Q.B (Q.B w x • v - Q.ε • Q.B v x • w) y +
      Q.B x (Q.B w y • v - Q.ε • Q.B v y • w) = 0
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [Q.B_swap v x,Q.B_swap w x]
    linear_combination -Q.B v y * Q.B w x * Q.ε_sq⟩

theorem elementary_apply (v w x : V) :
    (elementary Q v w).val x = Q.B w x • v - Q.ε • Q.B v x • w := rfl

/-- Bilinearity makes it sufficient to test a single vector space basis. -/
def tensor (Q : ClassicalSpace V) : V →ₗ[ℂ] V →ₗ[ℂ] matrixLie Q where
  toFun v :=
    { toFun := elementary Q v
      map_add' := fun w z ↦ by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change (elementary Q v (w+z)).val x =
          (elementary Q v w).val x + (elementary Q v z).val x
        simp only [elementary_apply,map_add,LinearMap.add_apply,add_smul,smul_add]
        abel
      map_smul' := fun c w ↦ by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change (elementary Q v (c • w)).val x = c • (elementary Q v w).val x
        simp only [elementary_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
          smul_sub,smul_smul]
        module }
  map_add' v w := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (elementary Q (v+w) z).val x =
      (elementary Q v z).val x + (elementary Q w z).val x
    simp only [elementary_apply,map_add,LinearMap.add_apply,add_smul,smul_add]
    abel
  map_smul' c v := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (elementary Q (c • v) z).val x = c • (elementary Q v z).val x
    simp only [elementary_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_sub,smul_smul]
    module

variable [FiniteDimensional ℂ V]

theorem decomposition (x : matrixLie Q) :
    ∑ i, elementary Q (x.val (base V i)) (mate Q i) = (2:ℂ) • x := by
  apply Subtype.ext
  change (matrixLie Q).subtype (∑ i, elementary Q (x.val (base V i)) (mate Q i)) =
    (matrixLie Q).subtype ((2:ℂ) • x)
  rw [map_sum,map_smul]
  apply LinearMap.ext
  intro y
  change (∑ i, (elementary Q (x.val (base V i)) (mate Q i)).val) y = (2:ℂ) • x.val y
  have he (i) : (elementary Q (x.val (base V i)) (mate Q i)).val y =
      (base V).repr y i • x.val (base V i) + Q.B (x.val y) (base V i) • mate Q i := by
    rw [elementary_apply,extract,eq_neg_of_add_eq_zero_left (x.prop (base V i) y),
      Q.B_swap (base V i) (x.val y),neg_smul,smul_neg,sub_neg_eq_add,smul_smul]
  rw [LinearMap.sum_apply]
  simp_rw [he]
  rw [Finset.sum_add_distrib,expand]
  have h := congrArg x.val ((base V).sum_repr y)
  simp only [map_sum,map_smul] at h
  rw [h,two_smul]

theorem spans (U : Submodule ℂ (matrixLie Q))
    (h : ∀ v w, elementary Q v w ∈ U) : U = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  apply (U.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp
  rw [← decomposition]
  exact Submodule.sum_mem _ fun _ _ ↦ h _ _

theorem basis_test {n : ℕ} (b : Basis (Fin n) ℂ V)
    (U : Submodule ℂ (matrixLie Q)) (h : ∀ i j, elementary Q (b i) (b j) ∈ U) :
    U = ⊤ := by
  refine spans U fun v w ↦ ?_
  change tensor Q v w ∈ U
  rw [← b.sum_repr v,← b.sum_repr w]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun i _ ↦ U.smul_mem _ (Submodule.sum_mem _ fun j _ ↦
    U.smul_mem _ (h j i))

end BMSZ.AC.Growth

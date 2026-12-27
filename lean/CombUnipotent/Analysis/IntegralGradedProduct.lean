import CombUnipotent.Analysis.IntegralGradedGood

/-! # Compact filtrations on finite sums of lifts -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

open MeasureTheory QuotientDual StarExact.IntegralTests
variable {K D I V J : Type*} [Group K] [Group D] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module ℂ V] {X : J → Type*}
  [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, TopologicalSpace (X j)]
  {i : K →* D} {t : ∀ j, D → X j →L[ℂ] X j} {P : Paths V D I}
  {F : ∀ j, Layers V (X j)}

def Differential.product (A : ∀ j, Differential P (t j)) : Differential P (piAct t) where
  atLine u := LinearMap.piMap (fun j ↦ (A j).atLine u)
  deriv u x L := by
    let M j := L.comp (ContinuousLinearMap.single ℂ X j)
    have h (z : ∀ j, X j) : L z = ∑ j, M j (z j) := by
      simp only [M,ContinuousLinearMap.comp_apply,ContinuousLinearMap.single_apply,
        ← map_sum,Finset.univ_sum_single]
    simp only [h]
    exact HasDerivAt.fun_sum fun j _ ↦ (A j).deriv u (x j) (M j)

omit [Group D] in
theorem Differential.product_apply (A : ∀ j, Differential P (t j)) (a : Coordinate V)
    (x : ∀ j, X j) (j : J) :
    (product A).act a x j = (A j).act a (x j) := by
  rw [act_apply,act_apply,Finset.sum_apply]
  rfl

namespace Layers
variable [∀ j, IsTopologicalAddGroup (X j)]

theorem Good.sum (h : ∀ j, Good P i (t j) (F j)) :
    Good P i (piAct t) (product F) where
  one x := funext fun j ↦ (h j).one (x j)
  mul g l x := funext fun j ↦ (h j).mul g l (x j)
  differential := by
    choose A hA using fun j ↦ (h j).differential
    refine ⟨Differential.product A,?_⟩
    funext a
    apply LinearMap.ext
    intro x
    funext j
    rw [Differential.product_apply,hA]
    rfl
  stable := by
    intro n k x hx
    exact (mem_product F _ _).mpr fun j ↦ (h j).stable n k _ ((mem_product F _ _).mp hx j)
  finite := by
    intro n
    have hF := fun j ↦ (h j).finite n
    let T := LinearMap.pi (fun j ↦ ((F j).space n).subtype.comp
      (LinearMap.proj j (φ := fun j ↦ (F j).space n)))
    apply Submodule.finiteDimensional_of_le (S₂ := T.range)
    exact fun x hx ↦ ⟨fun j ↦ ⟨x j,(mem_product F _ _).mp hx j⟩,rfl⟩
  exhaustive := by
    intro x hx
    let u := fun j ↦ (h j).hom
    let v : D →* ((∀ j, X j) →L[ℂ] (∀ j, X j)) :=
      ⟨⟨piAct t,ContinuousLinearMap.ext fun x ↦ funext fun j ↦ (h j).one (x j)⟩,
        fun g l ↦ ContinuousLinearMap.ext fun x ↦ funext fun j ↦ (h j).mul g l (x j)⟩
    have hx' (j) : FiniteOrbit i (t j) (x j) :=
      FiniteOrbit.map (σ := v) (ρ := u j) (ContinuousLinearMap.proj j) (fun _ _ ↦ rfl) hx
    choose N hN using fun j ↦ (h j).exhaustive (x j) (hx' j)
    obtain ⟨m,hm⟩ := (Set.finite_range N).bddAbove
    exact ⟨m,(mem_product F _ _).mpr fun j ↦
      (F j).mono (hm (Set.mem_range_self j)) (hN j)⟩
  good := by
    have hF := fun j ↦ (h j).good
    exact product_finite F

end Layers

end BMSZ.Analysis.SectionTen.Moment

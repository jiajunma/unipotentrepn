import CombUnipotent.AC.OrbitTests
import CombUnipotent.Homogeneous.LinearSymbols
import CombUnipotent.Analysis.IntegralLeviCayleyArc

/-! # Finite choices of principal opens and isomorphisms on translated subspaces -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}



variable [FiniteDimensional ℂ V]

theorem finite_opens {ι : Type} (f : ι → Zariski.functions (Module.End ℂ V)) :
    ∃ s : Set ι, s.Finite ∧ ∀ x i, (f i).val x ≠ 0 → ∃ j ∈ s, (f j).val x ≠ 0 := by
  let A := Zariski.functions (Module.End ℂ V)
  have hf : Algebra.FiniteType ℂ A :=
    Homogeneous.linearSymbols_finite (K := ℂ) (id : Module.End ℂ V → Module.End ℂ V)
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ _
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range f)).mp
    (IsNoetherian.noetherian (R := A) _)
  choose g hg using fun p : s ↦ hs p.prop
  refine ⟨Set.range g,Set.finite_range _,fun x i hi ↦ ?_⟩
  by_contra hn
  have hm (p : A) (hp : p ∈ Submodule.span A (s : Set A)) : p.val x = 0 := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      let q : s := ⟨p,hp⟩
      rw [show p = f (g q) from (hg q).symm]
      exact by_contra fun h ↦ hn ⟨_,Set.mem_range_self _,h⟩
    | zero => rfl
    | add p q _ _ h₁ h₂ =>
      change p.val x + q.val x = 0
      rw [h₁,h₂,zero_add]
    | smul a p _ h₁ =>
      change a.val x * p.val x = 0
      rw [h₁,mul_zero]
  exact hi (hm (f i) (by rw [← he]; exact Submodule.subset_span (Set.mem_range_self _)))

def leftMap (U : Submodule ℂ (Module.End ℂ V)) (g : Module.End ℂ V) :
    U →ₗ[ℂ] Module.End ℂ V :=
  (LinearMap.mul ℂ _ g).comp U.subtype

def openDet {U : Submodule ℂ (Module.End ℂ V)} (l : Module.End ℂ V →ₗ[ℂ] U) :
    Zariski.functions (Module.End ℂ V) :=
  ⟨fun g ↦ LinearMap.det (l.comp (leftMap U g)),Zariski.det_regular _ (by
    intro u a
    exact Zariski.linear ((a.comp l).comp ((LinearMap.mul ℂ _).flip u.val)))⟩

/-- A finite choice of linear projections works simultaneously for
all translates of a fixed subspace. -/
theorem finite_splits (U : Submodule ℂ (Module.End ℂ V)) :
    ∃ s : Set (Module.End ℂ V →ₗ[ℂ] U), s.Finite ∧
      ∀ g : V ≃ₗ[ℂ] V, ∃ l ∈ s, Function.Surjective (l.comp (leftMap U g.toLinearMap)) := by
  obtain ⟨s,hs,h⟩ := finite_opens (openDet (U := U))
  refine ⟨s,hs,fun g ↦ ?_⟩
  have hi : Function.Injective (leftMap U g.toLinearMap) := by
    intro x y he
    exact Subtype.ext (LinearMap.ext fun v ↦ g.injective (LinearMap.congr_fun he v))
  obtain ⟨l,hl⟩ := (leftMap U g.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  have hn : (openDet l).val g.toLinearMap ≠ 0 := by
    change LinearMap.det (l.comp (leftMap U g.toLinearMap)) ≠ 0
    rw [hl,LinearMap.det_id]
    exact one_ne_zero
  obtain ⟨k,hk,he⟩ := h _ _ hn
  exact ⟨k,hk,(CayleyArc.unit.mp he).surjective⟩

end BMSZ.AC.Boundary

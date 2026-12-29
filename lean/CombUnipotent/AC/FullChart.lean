import CombUnipotent.AC.FullArc
import CombUnipotent.Homogeneous.LinearSymbols

/-! # A finite family of translates of the Cayley chart -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical Topology ComplexConjugate
open Filter Graded
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

def determinant (g : Q.isometryGroup) : Zariski.functions (Module.End ℂ V) :=
  ⟨fun x ↦ LinearMap.det (g.val.toLinearMap+x), Zariski.det_regular _ (by
    intro v l
    simp only [LinearMap.add_apply,map_add]
    exact (Zariski.functions _).add_mem (Zariski.constant (l (g.val v)))
      (Zariski.linear (l.comp (LinearMap.applyₗ v))))⟩

theorem nonzero (g : Q.isometryGroup) : (determinant g).val g.val.toLinearMap ≠ 0 := by
  apply CayleyArc.unit.mpr
  change Function.Bijective (g.val.toLinearMap + g.val.toLinearMap)
  unfold Function.Bijective
  rw [← LinearMap.injective_iff_surjective,and_self]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change g.val x + g.val x = 0 at hx
  rw [← two_smul ℂ] at hx
  exact g.val.injective ((smul_eq_zero.mp hx).resolve_left two_ne_zero |>.trans (map_zero _).symm)

theorem no_minus {g h : Q.isometryGroup}
    (he : (determinant g).val h.val.toLinearMap ≠ 0) :
    NoMinus (h*g⁻¹).val := by
  intro x hx
  obtain ⟨y,rfl⟩ := g.val.surjective x
  change h.val (g.val.symm (g.val y)) = -g.val y at hx
  rw [LinearEquiv.symm_apply_apply] at hx
  have hv : (g.val.toLinearMap + h.val.toLinearMap) y = 0 := by
    change g.val y + h.val y = 0
    rw [hx,add_neg_cancel]
  have hi := ((CayleyArc.unit (p := g.val.toLinearMap + h.val.toLinearMap)).mp he).injective
  rw [hi (hv.trans (map_zero _).symm),map_zero]

/-- No assumption on the size or number of components enters this cover. -/
theorem chart_cover (Q : ClassicalSpace V) :
    ∃ T : Set Q.isometryGroup, T.Finite ∧
      ∀ h : Q.isometryGroup, ∃ g ∈ T, NoMinus (h*g⁻¹).val := by
  let A := Zariski.functions (Module.End ℂ V)
  have hf : Algebra.FiniteType ℂ A :=
    Homogeneous.linearSymbols_finite (K := ℂ) (id : Module.End ℂ V → Module.End ℂ V)
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ _
  let f : Q.isometryGroup → A := determinant
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range f)).mp
    (IsNoetherian.noetherian (R := A) _)
  choose g hg using fun p : s ↦ hs p.prop
  refine ⟨Set.range g,Set.finite_range _,fun h ↦ ?_⟩
  by_contra hn
  have hz (p : A) (hp : p ∈ Submodule.span A (s : Set A)) : p.val h.val.toLinearMap = 0 := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      let i : s := ⟨p,hp⟩
      rw [show p = f (g i) from (hg i).symm]
      exact by_contra fun hne ↦ hn ⟨_,Set.mem_range_self i,no_minus hne⟩
    | zero => rfl
    | add p q _ _ h₁ h₂ =>
      change p.val h.val.toLinearMap + q.val h.val.toLinearMap = 0
      rw [h₁,h₂,zero_add]
    | smul a p _ h₁ =>
      change a.val h.val.toLinearMap * p.val h.val.toLinearMap = 0
      rw [h₁,mul_zero]
  exact nonzero h (hz (f h) (by rw [← he]; exact Submodule.subset_span (Set.mem_range_self _)))

end BMSZ.AC.Isometry

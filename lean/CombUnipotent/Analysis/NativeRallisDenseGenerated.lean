import CombUnipotent.Analysis.NativeRallisDenseFinite

/-!
# Lifting Schwartz convolutions through a continuous intertwiner

In the direct case it suffices to generate each target itself.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

namespace Sections

variable {U : ClassicalGroup} {J : Type} [Fintype J] {Y : J → Sections U}
    {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : U.G → X →L[ℂ] X} {d : X →L[ℂ] (∀ j, (Y j).X)}
    {test : Set (U.G → ℂ)}

theorem onto_of_generation
    (he : ∀ g x, d (t g x) = Globalization.sumAction (fun j ↦ (Y j).τ) g (d x))
    (ha : Accepts U.dg id t test)
    (hf : ∀ y, FiniteOrbit U.native.K.subtype
      (Globalization.sumAction (fun j ↦ (Y j).τ)) y → y ∈ Set.range d)
    (hg : ∀ j, QuotientDual.Generated U.dg test (Y j).τ
      (FiniteOrbit U.native.K.subtype (Y j).τ)) :
    Function.Surjective d := by
  let r := Globalization.sumAction (fun j ↦ (Y j).τ)
  have hs (j : J) (y : (Y j).X) : Pi.single j y ∈ d.range := by
    let ι := ContinuousLinearMap.single ℂ (fun i ↦ (Y i).X) j
    have hι (g : U.G) (v : (Y j).X) : ι ((Y j).τ g v) = r g (ι v) := by
      funext i
      change ι ((Y j).τ g v) i = (Y i).τ g (ι v i)
      simp only [ι,ContinuousLinearMap.single_apply]
      by_cases hi : i = j
      · subst i
        simp
      simp [hi]
    obtain ⟨n,k,v,hk,hv,h⟩ := hg j y
    choose u hu using fun a ↦ hf _ (FiniteOrbit.map ι hι (hv a))
    choose x hx using fun a ↦ ha (k a) (hk a) (u a)
    refine ⟨∑ a, x a,?_⟩
    have := separating (X := ∀ j, (Y j).X)
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    change (L.comp d) (∑ a, x a) = (L.comp ι) y
    rw [map_sum,h]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hx]
    simp only [ContinuousLinearMap.comp_apply,id_eq,he,hu,hι,r]
  intro y
  change y ∈ d.range
  rw [← Finset.univ_sum_single y]
  exact Submodule.sum_mem _ fun j _ ↦ hs j (y j)

end Sections
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

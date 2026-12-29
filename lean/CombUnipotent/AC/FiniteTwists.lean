import CombUnipotent.AC.ArcIdeal
import CombUnipotent.AC.FullChart
import CombUnipotent.AC.TwistVariety

/-! # Finite isometry orbits of two-sided ideals and the component formula -/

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

theorem chart_invariant (J : TwoSidedIdeal (algebra Q)) (g : Q.isometryGroup)
    (hg : NoMinus g.val) {u : algebra Q} (hu : u ∈ J) : twist g u ∈ J := by
  obtain ⟨A,h⟩ := path g hg
  rw [← h]
  exact A.preserves J hu

theorem chart_same (J : TwoSidedIdeal (algebra Q)) (h g : Q.isometryGroup)
    (he : NoMinus (h*g⁻¹).val) : translate h J = translate g J := by
  have hi : NoMinus (g*h⁻¹).val := by
    intro x hx
    apply he
    have hm : (h*g⁻¹).val ((g*h⁻¹).val x) = x := by
      change (h*g⁻¹*(g*h⁻¹)).val x = _
      rw [← mul_assoc,inv_mul_cancel_right,mul_inv_cancel]
      rfl
    rw [hx,map_neg] at hm
    simpa only [neg_neg] using congrArg Neg.neg hm
  ext u
  rw [mem_translate,mem_translate]
  constructor
  · intro hu
    have ht := chart_invariant J _ hi hu
    rwa [← twist_mul,inv_mul_cancel_right] at ht
  · intro hu
    have ht := chart_invariant J _ he hu
    rwa [← twist_mul,inv_mul_cancel_right] at ht

/-- All two-sided ideals, without any primitivity or central character assumption. -/
theorem finite_conjugates (Q : ClassicalSpace V) : FiniteConjugates Q := by
  intro J
  obtain ⟨T,ht,h⟩ := chart_cover Q
  apply (ht.image fun g ↦ translate g J).subset
  rintro _ ⟨k,rfl⟩
  obtain ⟨g,hg,he⟩ := h k
  exact ⟨g,hg,(chart_same J k g he).symm⟩

theorem components (s : Cover G Q) : QuotientVarieties s :=
  quotient_varieties s (finite_conjugates Q)

end BMSZ.AC.Isometry

import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedPatch

/-! # Compact supports for all left compact translates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

/-- The support is controlled after every left compact translation. -/
def Covers (S : Set R.G) (f : testFunctions R.G) : Prop :=
  ∀ x ∉ S, ∀ k : R.native.K, f.val (k.val*x) = 0

variable {S U : Set R.G} {f g : testFunctions R.G}

theorem Covers.outside (h : Covers (R := R) S f) : ∀ x ∉ S, f.val x = 0 :=
  fun x hx ↦ by simpa only [Subgroup.coe_one,one_mul] using h x hx 1

theorem Covers.mono (h : Covers (R := R) S f) (he : S ⊆ U) : Covers (R := R) U f :=
  fun x hx ↦ h x (mt (@he x) hx)

theorem Covers.inter (h : Covers (R := R) S f) (h' : Covers (R := R) U f) :
    Covers (R := R) (S ∩ U) f := by
  intro x hx
  by_cases hs : x ∈ S
  · exact h' x fun hu ↦ hx ⟨hs,hu⟩
  exact h x hs

theorem Covers.add (h : Covers (R := R) S f) (h' : Covers (R := R) S g) :
    Covers (R := R) S (f+g) :=
  fun x hx k ↦ by simp [h x hx k,h' x hx k]

theorem Covers.scale (h : Covers (R := R) S f) (z : ℂ) :
    Covers (R := R) S (z • f) :=
  fun x hx k ↦ by simp [h x hx k]

theorem covering_compact (R : ClassicalGroup) (S : Set R.G) (hS : IsCompact S) :
    ∃ U : Set R.G, IsCompact U ∧
      ∀ f : testFunctions R.G, Function.support f.val ⊆ S → Covers (R := R) U f := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let m : R.native.K × S → R.G := fun z ↦ z.1.val⁻¹ * z.2.val
  have hm : Continuous m := (continuous_subtypeVal.comp continuous_fst).inv.mul
    (continuous_subtypeVal.comp continuous_snd)
  refine ⟨Set.range m,isCompact_range hm,fun f hf x hx k ↦ ?_⟩
  by_contra hn
  exact hx ⟨(k,⟨_,hf hn⟩),inv_mul_cancel_left _ _⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedCovers

/-! # The local extensions agree on overlaps of saturated supports -/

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

variable {t : tests R →ₗ[ℂ] ℂ} {T V : testFunctions R.G →ₗ[ℂ] ℂ}
  {S U : Set R.G} {f : testFunctions R.G}

theorem Patch.agree (p : Patch t S T) (q : Patch t U V)
    (hs : IsCompact S) (hu : IsCompact U)
    (hf : Covers (R := R) S f) (hg : Covers (R := R) U f) :
    T f = V f := by
  have hc : IsCompact (S ∩ U) := hs.inter hu
  have hn : FiniteOrder (R := R) (-V) := by simpa using q.bounded.scale (-1)
  obtain ⟨I,M,_,hb⟩ := (p.bounded.add hn) _ hc
  have h : (T + -V) f = 0 := by
    apply jetKernel_closure hc hb f (hf.inter hg).outside
    apply sampled_density f I hc (hf.inter hg)
    intro g he
    refine ⟨restrict R g,he,rfl,?_⟩
    have es := p.value g (fun x hx ↦ he x (fun h ↦ hx h.1))
    have eu := q.value g (fun x hx ↦ he x (fun h ↦ hx h.2))
    rw [LinearMap.add_apply,LinearMap.neg_apply,es,eu,add_neg_cancel]
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg,LinearMap.add_apply,
    LinearMap.neg_apply] using h)

theorem FiniteBound.covers (h : FiniteBound t) (f : testFunctions R.G) :
    ∃ S : Set R.G, IsCompact S ∧ Covers (R := R) S f ∧ ∃ T, Patch t S T := by
  obtain ⟨S,hS,hf⟩ := left_support (R := R) f.prop.1
  exact ⟨S,hS,hf,h.patch S hS⟩

theorem FiniteBound.consistent (h : FiniteBound t) (f : testFunctions R.G) :
    ∃ z : ℂ, ∀ (S : Set R.G), IsCompact S → Covers (R := R) S f →
      ∀ T, Patch t S T → z = T f := by
  obtain ⟨U,hu,hf,T,p⟩ := h.covers f
  exact ⟨T f,fun S hs hg V q ↦ p.agree q hu hs hf hg⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

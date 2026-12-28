import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedAgree

/-! # Global extension and exact finite order criterion -/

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

variable {t : tests R →ₗ[ℂ] ℂ}

namespace FiniteBound

def extend (h : FiniteBound t) : testFunctions R.G →ₗ[ℂ] ℂ where
  toFun f := (h.consistent f).choose
  map_add' f g := by
    obtain ⟨S,hs,hf,_⟩ := h.covers f
    obtain ⟨U,hu,hg,_⟩ := h.covers g
    have hy := hs.union hu
    have h₁ := hf.mono (Set.subset_union_left (t := U))
    have h₂ := hg.mono (Set.subset_union_right (s := S))
    obtain ⟨T,p⟩ := h.patch _ hy
    rw [(h.consistent (f+g)).choose_spec _ hy (h₁.add h₂) T p,
      (h.consistent f).choose_spec _ hy h₁ T p,
      (h.consistent g).choose_spec _ hy h₂ T p,map_add]
  map_smul' z f := by
    obtain ⟨S,hs,hf,T,p⟩ := h.covers f
    rw [(h.consistent (z • f)).choose_spec _ hs (hf.scale z) T p,
      (h.consistent f).choose_spec _ hs hf T p,map_smul]
    rfl

theorem extend_apply (h : FiniteBound t) {S : Set R.G} (hs : IsCompact S)
    {f : testFunctions R.G} (hf : Covers (R := R) S f)
    {T : testFunctions R.G →ₗ[ℂ] ℂ} (p : Patch t S T) :
    h.extend f = T f :=
  (h.consistent f).choose_spec S hs hf T p

theorem extend_bounded (h : FiniteBound t) : FiniteOrder h.extend := by
  intro S hs
  obtain ⟨U,hu,hU⟩ := covering_compact R S hs
  obtain ⟨T,p⟩ := h.patch _ hu
  obtain ⟨I,M,hM,hb⟩ := p.bounded S hs
  refine ⟨I,M,hM,fun f B hB hf hh ↦ ?_⟩
  rw [h.extend_apply hu (hU f hf) p]
  exact hb f B hB hf hh

theorem extend_restrict (h : FiniteBound t) : h.extend.comp (restrict R) = t := by
  apply LinearMap.ext
  intro g
  obtain ⟨S,hs,hg,T,p⟩ := h.covers (restrict R g)
  exact (h.extend_apply hs hg p).trans (p.value g hg.outside)

end FiniteBound

theorem finiteBound_iff :
    FiniteBound t ↔ ∃! T : testFunctions R.G →ₗ[ℂ] ℂ,
      FiniteOrder (R := R) T ∧ T.comp (restrict R) = t := by
  constructor
  · intro h
    exact ⟨h.extend,⟨h.extend_bounded,h.extend_restrict⟩,fun U hu ↦
      hu.1.ext h.extend_bounded (hu.2.trans h.extend_restrict.symm)⟩
  rintro ⟨T,⟨hT,rfl⟩,_⟩
  exact hT.finiteBound

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

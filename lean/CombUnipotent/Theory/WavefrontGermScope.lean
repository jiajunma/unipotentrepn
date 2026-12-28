import CombUnipotent.Theory.WavefrontGermContext
import CombUnipotent.Theory.ParabolicCycles

/-! # One character expansion scope for the whole fixed parabolic family -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

/-- The two indexed families are fixed before invoking a theorem.
The source action lives on the full Levi, including the linear factor. -/
structure ScopedCharacter where
  J : ParabolicModel
  L : Type
  G : Type
  [levi : Group L]
  [ambient : Group G]
  p : CharacterSpace.Parabolic L G
  π : J.Levi → Action L
  ρ : J.Levi → Action G

attribute [instance] ScopedCharacter.levi ScopedCharacter.ambient

namespace ScopedCharacter
variable (R : ScopedCharacter)

/-- Shared normalizations, then separate single-group germ expansions
on the requested members. There is no normalized trace formula here. -/
def Ordinary : Prop :=
  ∃ D : Context R.J.hp R.J.s R.J.xs R.p, ∀ e,
    R.J.restriction e ∈ R.J.source.bounded →
      Source D (R.π e) (R.J.source.wf (R.J.restriction e)) ∧
      Target D (R.ρ e) (R.J.target.wf (R.J.normalized e))

theorem equation (hk : 0 < finrank ℂ R.J.P)
    (hd : finrank ℂ (middle R.J.C R.J.P) = R.J.xs.sum)
    (hc : second R.J.xs ≤ finrank ℂ R.J.P)
    (h : R.p.Formula) (hm : ∀ e, (R.π e,R.ρ e) ∈ R.p.models)
    (ho : R.Ordinary) :
    WavefrontEquation R.J := by
  obtain ⟨D,ho⟩ := ho
  intro e he F hF
  rw [(R.J.hp.geometric_rule_iff R.J.hs hk hc).mp hF]
  exact D.induced R.J.hs hk hd hc h (hm e) (ho e he).1 (ho e he).2

end ScopedCharacter

end BMSZ.Theory.WavefrontRow.Incidence.Germs

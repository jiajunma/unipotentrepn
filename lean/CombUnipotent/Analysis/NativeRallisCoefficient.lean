import CombUnipotent.Analysis.OpenCellCompactWalMajorant
import CombUnipotent.Theory.GoodIntegralCompactAutomatic
import CombUnipotent.Theory.GoodIntegralCompactRead

/-!
# The coefficient estimate on the two normalized principal series

Use the actual right translation on the first section space and the compact
pairing with the reciprocal series. The spherical majorant only depends on
the inducing character and the split plane, even if the section models change.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG}

open Analysis.RadialPolynomial Analysis.OpenCell.Compact.Wallach
variable {ν : ℝ}
  (hpow : u.frame.native.forms.HasExponent u.frame.native.space
    (u.frame.native.splitCoordinates.middle u.frame.native.space u.frame.native.form)
    u.frame.native.diagonal u.frame.native.paper ψ ν)
  (hψ : Continuous ψ)

include hpow hψ in
theorem compact_coefficient (hm : NativePlane.maximal RG)
    (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L')
    (g : RG.G) (x : L.X) (y : L'.X) :
    ‖Cutoff.pairing RG.dk (S.compact (L.τ g x)) (T.compact y)‖ ≤
      u.frame.native.majorant ψ (RG.native.coord g) * ‖S.compact x‖ * ‖T.compact y‖ := by
  have hf (b : u.frame.native.large) (a : RG.G) :
      (scalarValues S).value x (b * a) =
        u.frame.native.char ψ b * (scalarValues S).value x a := by
    rw [← characterValue_on]
    exact (scalarValues S).left _ b.prop x a
  have he : ⇑(S.compact (L.τ g x)) = fun t : RG.native.K ↦ (scalarValues S).value x (t*g) := by
    funext t
    rw [← scalarValues_right]
    exact ((scalarValues S).compact _ t).symm
  rw [he]
  exact u.frame.native.section_bound hpow hψ hm _ _ _ hf ((scalarValues S).compact x) g

include hpow hψ in
/-- JAMS 6.7 with (6.5), for every split native chart, including rank zero. -/
theorem lemma_6_7 (hm : NativePlane.maximal RG) :
    (∃ L L', Nonempty (ScalarSection u ψ L) ∧
      Nonempty (ScalarSection u (reciprocal ψ) L')) ∧
    ∃ Ψ : Coord RG.sig.rank → ℝ,
      IsBounded RG.sig.kind.mult (Cutoff.exponent RG.sig.kind RG.sig.dim ν)
        RG.native.profile Ψ ∧ (∀ g, 0 < Ψ (RG.native.coord g)) ∧
      ∀ {L L'} (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L')
        (g : RG.G) (x : L.X) (y : L'.X),
        ‖Cutoff.pairing RG.dk (S.compact (L.τ g x)) (T.compact y)‖ ≤
          Ψ (RG.native.coord g) * ‖S.compact x‖ * ‖T.compact y‖ := by
  obtain ⟨X,⟨S⟩⟩ := normalized_exists u ψ hψ
  obtain ⟨Y,hY⟩ := reciprocal_exists S hψ
  exact ⟨⟨X,Y,⟨S⟩,hY⟩,u.frame.native.majorant ψ,
    u.frame.native.majorant_bounded hpow hψ hm,u.frame.native.majorant_pos hψ,
    fun S T ↦ compact_coefficient hpow hψ hm S T⟩

end BMSZ.Theory.GoodIntegral.Directional

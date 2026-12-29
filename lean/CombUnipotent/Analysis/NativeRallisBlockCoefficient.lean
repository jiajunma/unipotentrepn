import CombUnipotent.Analysis.NativeRallisBlockValues
import CombUnipotent.Analysis.NativeRallisBlockNormalized

/-! # The bound of Lemma 6.7 in both compact pictures -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional.OnBlocks
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind}
  {Z : BlockRow AG UG RG s}
  {u : Z.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG}

open Analysis.RadialPolynomial Analysis.OpenCell.Compact.Wallach
variable {ν : ℝ}
  (hψ : Continuous ψ)

include hψ in
theorem compact_coefficient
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
  let p := u.frame.native
  have hh : (fun k : RG.native.K ↦ (scalarValues S).value x (k*g)) =
      Cutoff.translate (fun k ↦ p.char ψ (p.shift.factor g k)) (p.shift.action g).move
        (S.compact x) := by
    funext k
    change (scalarValues S).value x (RG.native.K.subtype k * g) = _
    rw [← p.shift.factorization g k,hf,(scalarValues S).compact]
    rfl
  rw [hh,BlockPlane.majorant,← p.profile_eq hψ]
  exact Cutoff.compact_sup_bound _
    (p.shift.integrable continuous_subtypeVal (p.char_cont hψ) p.closed_large g) _ _

namespace SiegelCharacter

theorem principal_bound (hψ : Continuous ψ) (hν : hasPower u ψ ν) :
    (∃ L L', Nonempty (ScalarSection u ψ L) ∧
      Nonempty (ScalarSection u (reciprocal ψ) L')) ∧
    ∃ Ψ : Coord RG.sig.rank → ℝ,
      IsBounded RG.sig.kind.mult (RG.sig.kind.mult - 2 * |ν| - RG.sig.dim / (2 : ℝ))
        RG.native.profile Ψ ∧ (∀ g, 0 < Ψ (RG.native.coord g)) ∧
      ∀ {L L'} (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L')
        (g : RG.G) (x : L.X) (y : L'.X),
        ‖Cutoff.pairing RG.dk (S.compact (L.τ g x)) (T.compact y)‖ ≤
          Ψ (RG.native.coord g) * ‖S.compact x‖ * ‖T.compact y‖ := by
  obtain ⟨X,⟨S⟩⟩ := normalized_exists u ψ hψ
  obtain ⟨Y,hY⟩ := reciprocal_exists S hψ
  exact ⟨⟨X,Y,⟨S⟩,hY⟩,u.frame.native.majorant ψ,
    u.frame.native.majorant_bounded (exponent_iff.mpr hν) hψ (on_plane u).1,
    u.frame.native.majorant_pos hψ,fun S T ↦ compact_coefficient hψ S T⟩

end SiegelCharacter

end BMSZ.Theory.GoodIntegral.Directional.OnBlocks

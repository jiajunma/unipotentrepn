import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedSupport
import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalComparison

/-! # The common compact-finite tests on a simple admissible module -/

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

variable {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (r : characters R ∈ D.characters R.G)

variable (a : Admitted R A) (sa : A.Simple)

include r a sa

theorem test_range :
    ∃ φ : tests R, Nontrivial (evaluation a φ).op.range := by
  have h := hCharacterIndependent.out _ r Unit (fun _ ↦ A)
    (fun _ ↦ a) (fun _ ↦ sa) (fun _ _ _ _ ↦ Subsingleton.elim ..)
  have hn : (characters R).trace A ≠ 0 := h.ne_zero ()
  rw [trace_of a] at hn
  by_contra hn'
  have hz := not_exists.mp hn'
  apply hn
  apply LinearMap.ext
  intro φ
  let t := (evaluation a φ).op.toLinearMap
  have : FiniteDimensional ℂ t.range := (evaluation a φ).finite
  have : Subsingleton t.range := not_nontrivial_iff_subsingleton.mp (hz φ)
  change FiniteTrace.tr t = 0
  have he : (0 : ℂ) • t = t := by
    ext x
    rw [LinearMap.smul_apply,zero_smul]
    exact congrArg Subtype.val (Subsingleton.elim (0 : t.range) (t.rangeRestrict x))
  have w := FiniteTrace.smul 0 t
  rwa [he,zero_mul] at w

theorem scalar (p : A.V →L[ℂ] A.V) (hp : A.Intertwines A p) :
    ∃ z : ℂ, ∀ x, p x = z • x := by
  obtain ⟨φ,hφ⟩ := test_range r a sa
  let T := evaluation a φ
  have := T.finite
  have : Nontrivial T.op.range := hφ
  have hv : ∀ x ∈ T.op.range, p.toLinearMap x ∈ T.op.range := by
    rintro _ ⟨y,rfl⟩
    exact ⟨p y,(T.intertwines T a.1 p hp y).symm⟩
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (p.toLinearMap.restrict hv)
  obtain ⟨v,he,hn⟩ := hz.exists_hasEigenvector
  let F := p - z • ContinuousLinearMap.id ℂ A.V
  have hF (y) : y ∈ F.ker ↔ p y = z • y := sub_eq_zero
  have hs : Stable A F.ker := by
    intro g y hy
    rw [hF,hp,(hF _).mp hy,map_smul]
  have htop : F.ker = ⊤ := (sa.2 F.ker F.isClosed_ker hs).resolve_left (by
    intro hbot
    have hv' : v.val ∈ F.ker := (hF _).mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp he))
    rw [hbot] at hv'
    exact hn (Subtype.ext hv'))
  exact ⟨z,fun y ↦ (hF y).mp (htop.symm ▸ Submodule.mem_top)⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

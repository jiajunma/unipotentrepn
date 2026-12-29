import CombUnipotent.Theory.GoodIntegralOscillatorLadderSource
import CombUnipotent.Theory.GoodIntegralOscillatorLadderCompact

/-! # Compact rotations on the residual side of the full quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Orbital
open Ladder
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {k : K n} {r κ : ℕ}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

def target (d : ClassicalGroup.Diagram S A U R l m n) (k : K n) (b : R.G) :=
  moved k (d.ambient.atPoint (b,1))

theorem target_compact (b : R.native.K) : (target d k b.val).UnitaryFrame := by
  let F := SiegelDistribution.rotate d.D₀.basis k
  let g := Symplectic.pair d.D₀.howe (rep R b.val) (rep S 1)
  have hg : g.val ∈ (R.space.howeSpace S.space d.D₀.howe).compactGroup := by
    refine R.space.howeAction_mem_compactGroup S.space d.D₀.howe
      (a := (rep R b.val).val) (b := (rep S 1).val) b.property ?_
    rw [map_one]
    exact S.space.compactGroup.one_mem
  refine F.unitary_of_compact rfl g hg _ ?_
  intro x z
  exact (implemented d k b.val 1 (point x z)).trans (F.canonical_point g rfl x z)

theorem target_quotient (b : R.G) (u : Model n) :
    residual d.ambient b (quotient d k u) = quotient d k ((target d k b).op u) := by
  let a := Symplectic.source d.ambient
  let T := (turnModel k).op
  change proj a ((d.ambient.atPoint (b,1)).op (T.symm u)) =
    proj a (T.symm (T ((d.ambient.atPoint (b,1)).op (T.symm u))))
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem target_cutoff (b : R.native.K) (r : ℕ) (u : Model n) (hu : u ∈ cutoff n r) :
    (target d k b.val).op u ∈ cutoff n r := by
  induction r generalizing u with
  | zero =>
    rw [cutoff,Submodule.mem_bot] at hu
    rw [hu,map_zero]
    exact Submodule.zero_mem _
  | succ r ih =>
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add]
    exact Submodule.mem_sup.mpr
      ⟨_,unitary_mem (target_compact b) hv,_,ih w hw,rfl⟩

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral

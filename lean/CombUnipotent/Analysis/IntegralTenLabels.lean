import CombUnipotent.MYD.FixedForm
import CombUnipotent.MYD.LinearBranches
import CombUnipotent.MYD.CycleParameter
import CombUnipotent.MYD.TypedTwist
import CombUnipotent.MYD.CycleBase
import CombUnipotent.Analysis.IntegralTenRead

/-! # The ordinary painted parameters supply the cycle and its support -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace Ordinary
open DualPart

variable {S A : Stage} {x : ℕ} {xs : DualPart} {τ υ : PBP} {w : PPSet} {γ : RootType}

theorem cycle_member (h : OrbitInput xs γ) (ht : (τ,w) ∈ extended xs γ) :
    (τ.cycle w).realize ∈ fibreSpan (ordinary γ) (bvCols xs γ) τ.signature := by
  apply mem_fibreSpan
  intro z hz
  obtain ⟨E,hE,hs,rfl⟩ := ((prop_4_10 h ht).2.2 _ hz).2
  rw [PBP.gradingSignature_eq,unmark_sig] at hs
  refine ⟨E,(typed_iff_validFor γ E).mpr hE.valid,hE.shape,?_,rfl⟩
  exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst hs))
    (Int.ofNat_inj.mp (congrArg Prod.snd hs))

/-- The row and actual paint, including the primitive selection. -/
structure Label (S : Stage) (τ : PBP) (w : PPSet) : Prop where
  input : OrbitInput S.rows τ.γ
  member : (τ,w) ∈ extended S.rows τ.γ
  kind : S.sig.kind = ordinary τ.γ
  signature : S.signs = τ.signature
  cycle : S.cycle = (τ.cycle w).realize

variable (h : Label S τ w)
include h

theorem Label.visible : S.cycle ≠ 0 :=
  h.cycle.trans_ne (prop_4_10 h.input h.member).1

theorem Label.fibre : S.cycle ∈ fibreSpan S.sig.kind (bvCols S.rows τ.γ) S.signs := by
  rw [h.cycle,h.kind,h.signature]
  exact cycle_member h.input h.member

theorem Label.dim : S.sig.dim = orbitDim S.rows τ.γ := by
  change S.signs.1 + S.signs.2 = _
  rw [h.signature]
  exact extended_dimension h.input h.member

theorem Label.nonempty (hsize : 2 ≤ S.sig.dim) : τ.depth ≠ 0 := by
  intro hn
  have ha : 2 ≤ τ.signature.1 + τ.signature.2 := by rw [← h.signature]; exact hsize
  have hs := PBP.empty_signature hn
  cases hγ : τ.γ <;> rw [hγ] at hs <;> simp [PBP.tag] at hs <;> omega

end Ordinary

end InductionStep

end BMSZ.Analysis.SectionTen

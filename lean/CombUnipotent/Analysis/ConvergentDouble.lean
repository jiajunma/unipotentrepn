import CombUnipotent.Analysis.IntegralTenActualOutputs
import CombUnipotent.Analysis.SymplecticSummand

/-!
# One source exponent for the two integral lifts

For a prescribed extra margin ε in the second lift we move the loss
back to the source. This tests the exponent supplied by the joint
estimate. A particular quotient may admit better bounds.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open MeasureTheory QuotientDual
open BMSZ.Analysis.Positive RootDensity Symplectic Heisenberg
open Symplectic.Two ActualMargins
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace ClassicalGroup.Diagram
variable {A S U R : ClassicalGroup} {l m n : ℕ} (d : Diagram S A U R l m n)
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable {ε : ℝ}

omit [IsTopologicalAddGroup V] in
include d in
/-- The joint test as a single application of Definition 6.9 with a
shifted source threshold, together with the ambient dimension test. -/
theorem source_test_iff (hε : 0 ≤ ε) :
    (ε < ActualMargins.second S.sig A.sig U.sig ∧
      Convergent A.native.geometry A.sig.kind.mult
        (A.sig.kind.nu A.sig.dim + loss S.sig.kind.delta (ActualMargins.second S.sig A.sig U.sig - ε))
        S.sig.dim A.native.profile π J) ↔
    ∃ μ, Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J ∧
      Margins S.sig A.sig U.sig μ ∧
      S.sig.kind.nu S.sig.dim + ε - U.sig.dim < Symplectic.corrected S.sig A.sig μ := by
  have shift (μ : ℝ) :
      A.sig.kind.nu A.sig.dim + loss S.sig.kind.delta (ActualMargins.second S.sig A.sig U.sig - ε) -
        S.sig.dim < μ ↔
      0 < ActualMargins.first S.sig A.sig μ ∧
        S.sig.kind.delta + ε < ActualMargins.first S.sig A.sig μ + ActualMargins.second S.sig A.sig U.sig := by
    rw [sub_lt_iff_lt_add, ← lt_sub_iff_add_lt', loss, max_lt_iff, ActualMargins.first]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨he,μ,hμ,hb⟩
    obtain ⟨hd,hde⟩ := (shift μ).mp hμ
    exact ⟨μ,hb,⟨d.src,d.tgt,hd,hε.trans_lt he,by linarith⟩,
      (Symplectic.second_iff S.sig A.sig U.sig μ ε).mpr ⟨he,hde⟩⟩
  · rintro ⟨μ,hb,hm,ht⟩
    obtain ⟨he,hde⟩ := (Symplectic.second_iff S.sig A.sig U.sig μ ε).mp ht
    exact ⟨he,μ,(shift μ).mpr ⟨hm.initial,hde⟩,hb⟩

variable [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E]

/-- Both orders and both quotient estimates for every twist and every
realization of the integrals. The convergence assertion is on the very
same first quotient that occurs in the comparison of the two orders. -/
def AtLevel (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ ε : ℝ) : Prop :=
  ∀ γ : UnitaryCharacter A.G,
    Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim)
      S.sig.dim A.native.profile (γ.twist π) J ∧
    Nonempty (d.Integrals γ π J μ) ∧
    ∀ Z : d.Integrals γ π J μ, d.Estimates γ Z ∧
      Convergent S.native.geometry S.sig.kind.mult (S.sig.kind.nu S.sig.dim + ε)
        U.sig.dim S.native.profile ((Symplectic.target d.first).onQuotient (Z.I.source.step 1))
        (Pairing.reduce (Z.I.source.form 1))

variable (ph : d.Phases) (hπ : ∀ x, Continuous fun g ↦ π g x)
include ph hπ

theorem estimates_at_level
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hm : Margins S.sig A.sig U.sig μ)
    (ht : S.sig.kind.nu S.sig.dim + ε - U.sig.dim < Symplectic.corrected S.sig A.sig μ) :
    d.AtLevel π J μ ε := by
  intro γ
  obtain ⟨hn,ha⟩ := d.estimates γ ph hm hπ hb
  have hd := hm.initial
  unfold ActualMargins.first at hd
  exact ⟨⟨μ,by linarith,(γ.bounded π J).mpr hb⟩,hn,fun Z ↦
    ⟨ha Z,_,ht,Z.first_bound (A.native.haar A.dg) hm S.native.hc A.native.hc
      S.native.geometry⟩⟩

theorem estimates_of_convergent (hε : 0 ≤ ε) (he : ε < ActualMargins.second S.sig A.sig U.sig)
    (h : Convergent A.native.geometry A.sig.kind.mult
      (A.sig.kind.nu A.sig.dim + loss S.sig.kind.delta (ActualMargins.second S.sig A.sig U.sig - ε))
      S.sig.dim A.native.profile π J) :
    ∃ μ, Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J ∧
      d.AtLevel π J μ ε := by
  obtain ⟨μ,hb,hm,ht⟩ := (d.source_test_iff hε).mp ⟨he,h⟩
  exact ⟨μ,hb,d.estimates_at_level ph hπ hb hm ht⟩

/-- Corrected 7.11 for each summand of 7.9 including the smaller
quaternionic summand. The unconditional conclusion here is ordinary
convergence, as required in 7.12 and 10.6. -/
theorem estimates_of_summand {k κ : ℕ} (ha : Appears S.sig A.sig U.sig k κ)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(κ : ℝ) - 1 < μ) :
    d.AtLevel π J μ 0 ∧
      (S.sig.dim + 2 = k ∨
        -(κ : ℝ) - (if S.sig.kind = .B ∨ S.sig.kind = .Cstar then 0 else 1) < μ →
        d.AtLevel π J μ S.sig.kind.extra) := by
  have hm := (ha.margins hμ).1
  refine ⟨d.estimates_at_level ph hπ hb hm ?_,
    fun h ↦ d.estimates_at_level ph hπ hb hm (ha.over_test hμ h)⟩
  exact (Symplectic.second_iff S.sig A.sig U.sig μ 0).mpr (by simpa using And.intro hm.middle hm.joint)

end ClassicalGroup.Diagram
end BMSZ.Analysis.SectionTen.InductionStep

import CombUnipotent.Analysis.NativeRallisRows

/-!
# A single list of pairs for the two comparisons

Choose the blocks and diagrams before asking for any of the three ordinary
representation-theoretic inputs. The scalar decomposition and both integral
orders use these same groups, oscillators, actions and Haar normalizations.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity OscillatorChoice.Rallis Family
open QuotientDual Heisenberg StarExact.IntegralTests
open scoped Classical
attribute [local instance] Two.model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2

variable {s : Kind} {k : ℕ} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

namespace Rows
variable (Z : Rows s xs q A U R) [LocalAssumptions Z.support]

theorem direct_sum (hs : s ≠ .Cstar) :
    let P := Z.normalizedProblem
    ∃ e : (∀ i, P.family.space i) ≃L[ℂ] (∀ j, (P.factors.series j).X),
      ∀ g z, e (piAct P.family.action g z) =
        piAct (fun j a ↦ (P.factors.series j).τ a) g (e z) :=
  direct _ Z.decomposition hs

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [ContinuousSMul ℂ E] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

/-- All reverse comparisons use the large action and its Haar pairing, even
at the endpoint. This step does not yet identify the induced module. -/
theorem all_orders (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ) :
    Z.normalizedProblem.Rallis ∧
    (∀ i, let F := Z.doubled i
      F.d.RallisOrders F.standard (Z.appears i) π J μ 0) ∧
    ∀ hc : s = .Cstar, Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc) ∧
      ∀ j, let F := Z.entry hc j
           let p := OscillatorChoice.standard F.phases
           F.row.RallisOrders p (Z.lower_appears hc j) π J μ Kind.Cstar.extra :=
  ⟨Z.decomposition,fun i ↦ (Z.upper_orders hπ hb hμ i (Z.upper_mem i)).1,
    fun hc ↦ ⟨Z.strict hc,fun j ↦ (Z.lower_orders hπ hb hμ hc j (Z.lower_mem hc j)).2⟩⟩

end Rows

/-- For every admissible size and specified large group, choose the family
independently of the inputs, then apply the comparison at that family. -/
theorem all_rallis (a : Allowed s k) (r : R.CoverData) (e : Large s k R.sig) :
    ∃ (xs : DualPart) (q : Signs) (A U : ClassicalGroup) (Z : Rows s xs q A U R),
      xs.sum = k ∧ Z.support.siegel = ∅ ∧
      ∀ [LocalAssumptions Z.support], Z.normalizedProblem.Rallis ∧
        ∀ hc : s = .Cstar, Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc) := by
  obtain ⟨ys,p,A,U,h,⟨Z⟩⟩ := rows_exist a r e
  refine ⟨ys,p,A,U,Z,h,Z.no_siegel,?_⟩
  intro
  exact ⟨Z.decomposition,Z.strict⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange

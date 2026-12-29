import CombUnipotent.Analysis.NativeRallisOrders
import CombUnipotent.Analysis.NativeRallisOuter

/-!
# Both orders of integration for one simultaneous family

The two exterior groups and the given embedding are kept throughout. The
ordinary threshold suffices for the direct sum and the smaller quaternionic
terms have the additional margin. Every twist is allowed in the integrals.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity OscillatorChoice.Rallis Family.SiegelFactors
open Family (Lower)
open ActualMargins (Split)
open QuotientDual Heisenberg
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  {κ : ℕ} {t : Signature}

/-- Start with an arbitrary prescribed split of positive residual rank. -/
theorem on_blocks (B : Block.System A U R) (h : Split t A.sig U.sig κ) (hp : 0 < κ) :
    ∃ (xs : DualPart) (Z : Rows t.kind xs (A.sig.p,A.sig.q) A U R),
      xs.sum = t.dim ∧ Z.block = B ∧ kappa t.kind xs.sum A.sig.dim = κ := by
  obtain ⟨ys,g,hy,ha,hu,hκ⟩ := outer h hp
  exact ⟨ys,⟨g,B,ha.symm,hu.symm⟩,hy,rfl,hκ⟩

namespace Rows
variable (Z : Rows s xs q A U R)

include Z in
theorem lower_appears (hc : s = .Cstar) (j : Lower xs) :
    Appears (LowerFamily.group j).sig A.sig U.sig xs.sum (kappa s xs.sum (q.1+q.2)) := by
  have h : Split (sig Z.setup Z.index) A.sig U.sig (kappa s xs.sum (q.1+q.2)) := by
    rw [Z.left,Z.right]
    exact split Z.setup _
  have ht : (sig Z.setup Z.index).dim = xs.sum := (row Z.setup _).2
  exact .inr ⟨_,h,hc,LowerFamily.kind j,(LowerFamily.size Z.setup.size j).trans ht.symm,ht⟩

theorem lower_blocks (hc : s = .Cstar) (j : Lower xs) :
    (Z.entry hc j).row.j = Z.block.j ∧ (Z.entry hc j).row.ι = Z.block.ι ∧
      (Z.entry hc j).row.space = Z.block.space :=
  ⟨(Z.entry hc j).left.trans (Z.doubled _).source,(Z.entry hc j).right.trans (Z.doubled _).target,
    (Z.entry hc j).space.trans (Z.doubled _).space⟩

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [ContinuousSMul ℂ E] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
  {L : LocalData} [LocalAssumptions L]

include hπ hb hμ

theorem upper_orders (i : Cases s xs) (m : Z.upper i ∈ L.howePairs) :
    let F := Z.doubled i
    F.d.RallisOrders F.standard (Z.appears i) π J μ 0 ∧
    (strictExtra s (kappa s xs.sum (q.1+q.2)) < μ →
      F.d.RallisOrders F.standard (Z.appears i) π J μ s.extra) := by
  let F := Z.doubled i
  have h := F.d.orders_of_summand F.standard (Z.appears i) (fun _ ↦ m) hπ hb hμ
  have he : (Z.group i).sig.kind = s := by rw [Z.signature]; rfl
  exact ⟨h.1,fun t ↦ by simpa only [he] using h.2 (.inr (by rwa [he]))⟩

theorem lower_orders (hc : s = .Cstar) (j : Lower xs)
    (m : 0 < (LowerFamily.group j).sig.dim → Z.lowerPair hc j ∈ L.howePairs) :
    let F := Z.entry hc j
    let p := OscillatorChoice.standard F.phases
    F.row.RallisOrders p (Z.lower_appears hc j) π J μ 0 ∧
    F.row.RallisOrders p (Z.lower_appears hc j) π J μ Kind.Cstar.extra := by
  let F := Z.entry hc j
  have h := F.row.orders_of_summand (OscillatorChoice.standard F.phases)
    (Z.lower_appears hc j) m hπ hb hμ
  exact ⟨h.1,by simpa only [LowerFamily.kind] using h.2 (.inl (LowerFamily.size Z.setup.size j))⟩

end Rows
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange

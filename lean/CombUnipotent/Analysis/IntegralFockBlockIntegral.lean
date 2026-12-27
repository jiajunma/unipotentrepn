import CombUnipotent.Analysis.IntegralFockBlockDiagram

/-! # Construction of the simultaneous integrals with no oscillator input -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U R : ClassicalGroup} {S : ClassicalGroup} {l m n : ℕ}
open MeasureTheory QuotientDual RadialPolynomial ActualMargins
attribute [local instance] model_poly CompletedTensor.polynormable
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  [PolynormableSpace ℂ E] [FirstCountableTopology E]

theorem StandardDiagram.integral {d : Diagram S A U R l m n} (p : StandardDiagram d)
    (h : Margins S.sig A.sig U.sig μ) (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) :
    d.Conclusion π J μ := by
  have := A.right
  have := S.right
  have := A.σfinite
  have := S.σfinite
  exact p.normalization.proposition_7_4 S.native.geometry A.native.geometry
    R.native.geometry h hπ (pairing hb) hb

theorem System.proposition_7_4 (B : System A U R) (s : S.CoverData)
    (h : Margins S.sig A.sig U.sig μ) :
    ∃ (l m n : ℕ) (d : Diagram S A U R l m n),
      d.j = B.j ∧ d.ι = B.ι ∧ d.space = B.space ∧ StandardDiagram d ∧
        ∀ (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V),
        (∀ x, Continuous fun g ↦ π g x) →
        Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J →
        d.Conclusion π J μ := by
  obtain ⟨l,m,n,d,hj,hi,he,p⟩ := B.standard s h.start h.stop
  exact ⟨l,m,n,d,hj,hi,he,p,fun _ _ ↦ p.integral h⟩

theorem proposition_7_4 (s : S.CoverData) (a : A.CoverData) (u : U.CoverData) (r : R.CoverData)
    (H : ActualExtension.Ambient A.sig U.sig R.sig)
    (ha : A.sig.kind = S.sig.kind.dual) (hu : U.sig.kind = S.sig.kind.dual)
    (h₁ : 0 < ActualMargins.first S.sig A.sig μ) (h₂ : 0 < ActualMargins.second S.sig A.sig U.sig)
    (h₃ : (S.sig.kind = .Cstar ∨ S.sig.kind = .Dstar) →
      ActualMargins.second S.sig A.sig U.sig = 2 → 2 < ActualMargins.first S.sig A.sig μ) :
    ∃ (l m n : ℕ) (d : Diagram S A U R l m n), StandardDiagram d ∧
      Continuous d.j ∧ Continuous d.ι ∧ Function.Injective d.j ∧ Function.Injective d.ι ∧
      (∀ g y, Commute (d.j g) (d.ι y)) ∧
      ∀ (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V),
        (∀ x, Continuous fun g ↦ π g x) →
        Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J →
        d.Conclusion π J μ := by
  obtain ⟨l,m,n,d,p,hj,hi,hx,hy,hc⟩ := (exists_iff s a u r).mpr ⟨ha,hu,H⟩
  exact ⟨l,m,n,d,p,hj,hi,hx,hy,hc,fun _ _ ↦ p.integral ((Margins.iff ha hu h₁ h₂).mpr h₃)⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block

import CombUnipotent.Analysis.IntegralTenActualOutputs

/-! # The smaller quaternionic summands and the selected induction step -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical ComplexConjugate
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology
open BMSZ.Analysis.Positive RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial Symplectic.Two ActualMargins Heisenberg.TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace ClassicalGroup.Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]

variable {I : Type} {F : Family A U R s xs q} (L : F.Residue I)

/-- This stronger integrability assertion does not replace the full
coinvariants in the residual exact sequence. -/
theorem Residue.averages (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (hC : s = .Cstar) (k : Cases s xs) (r : I) (γ : UnitaryCharacter A.G) :
    ActualMargins.first (L.H r).sig A.sig μ = ActualMargins.first (F.S k).sig A.sig μ - 2 ∧
    ActualMargins.second (L.H r).sig A.sig U.sig = 6 ∧
    Nonempty ((L.d r).Integrals γ π J μ) ∧
    ∀ Z : (L.d r).Integrals γ π J μ, (L.d r).Estimates γ Z ∧
      Convergent (L.H r).native.geometry (L.H r).sig.kind.mult
        ((L.H r).sig.kind.nu (L.H r).sig.dim + (L.H r).sig.kind.extra)
        U.sig.dim (L.H r).native.profile
        ((Symplectic.target (L.d r).first).onQuotient (Z.I.source.step 1))
        (Pairing.reduce (Z.I.source.form 1)) := by
  have he : (F.S k).sig.dim = xs.sum := by
    have hd := (test_data h.part h.star_even hv k.property).1
    exact (congrArg (fun u : Signs ↦ u.1 + u.2) (F.signs k)).trans hd
  obtain ⟨h₁,h₂,_⟩ := (F.split h hv k).smaller ((F.kind k).trans hC) (L.H r).sig (L.kind r)
    ((L.size r).trans he.symm) hμ
  obtain ⟨hm,ht⟩ := L.margins h hv hμ hC k r
  obtain ⟨hn,hs⟩ := (L.d r).estimates γ (L.phase r) hm hπ hb
  refine ⟨h₁,h₂,hn,fun Z ↦ ⟨hs Z,?_⟩⟩
  obtain ⟨_,_,_,c⟩ := (hs Z).1
  exact ⟨_,ht,c.bound⟩

end ClassicalGroup.Family

namespace Theta
open ClassicalGroup
variable {S A : Stage} {x : ℕ} {X : Smooth A}
  (T : Theta S X x) (P : Program S A)
  {U R : ClassicalGroup} (F : Family A.toClassicalGroup U R S.sig.kind P.orbit A.signs)
  {b : Witness X}

theorem actual_ambient (he : T.Selected P F) (r : T.Source P b)
    (geo : F.UpperBounds X.π b.pair A.order A.cycle)
    (hd : F.PrincipalData X.π b.pair A.cycle) :
    F.Outputs X.π b.pair A.order A.cycle ∧ Nonempty (T.Ambient P b) := by
  have hm := T.selected_range P F he r
  have H := F.measure P.setup P.member X.strong b.bound hm geo ⟨P.index,P.in_tests⟩ hd
  exact ⟨H.outputs P.setup P.member X.strong b.bound hm geo,T.combined_ambient P F he H.combined⟩

theorem actual_step (d : T.Theory) (c : T.Twists P) (hp : Predecessor A) (r : Result X)
    (hu : UniqueMetric X) (he : T.Selected P F)
    (geo : F.UpperBounds X.π b.pair A.order A.cycle)
    (hd : F.PrincipalData X.π b.pair A.cycle) :
    F.Outputs X.π b.pair A.order A.cycle ∧ Result T.rep ∧
    ∀ w : Witness X, Nonempty (T.Integral w) ∧ ∀ L : T.Integral w, T.Identifies L := by
  obtain ⟨h,⟨m⟩⟩ := T.actual_ambient P F he (T.source_data P b c hp r) geo hd
  exact ⟨h,(m.advance c d hp r).1,fun w ↦
    ⟨T.integral_exists w hp,fun I ↦ (T.induction_step d hp r (m.change hu c I)).2⟩⟩

theorem actual_real_forms (d : T.Theory) (c : T.Twists P) (h : T.RealForms P)
    (hp : Predecessor A) (r : Result X) (hu : UniqueMetric X) :
    ∃ (b : Witness X) (U R : ClassicalGroup)
      (F : Family A.toClassicalGroup U R S.sig.kind P.orbit A.signs),
      T.Selected P F ∧ F.Outputs X.π b.pair A.order A.cycle ∧ Result T.rep ∧
      ∀ w : Witness X, Nonempty (T.Integral w) ∧ ∀ L : T.Integral w, T.Identifies L := by
  obtain ⟨a⟩ := r.unitary
  obtain ⟨w,U,R,F,_,he,geo,hd⟩ := h ⟨a,T.source_data P a c hp r⟩
  exact ⟨w,U,R,F,he,T.actual_step P F d c hp r hu he geo hd⟩

end Theta

end BMSZ.Analysis.SectionTen.InductionStep

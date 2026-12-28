import CombUnipotent.Analysis.IntegralTenActualTransfer

/-! # The two sharp cycle formulas for every signature and twist -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical ComplexConjugate
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology
open BMSZ.Analysis.Positive RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial Symplectic.Two ActualMargins Heisenberg.TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace ClassicalGroup.Diagram
variable {A S U R : ClassicalGroup} {l m n : ℕ} (d : Diagram S A U R l m n)
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]
variable (γ : UnitaryCharacter A.G)
variable {C : Associated.{0} S.G} {D : Associated.{0} U.G} {a b : Three}
  {P : MarkedCycle} {Q : MarkedCycle → MarkedCycle}

/-- Both integral cycles and the full cycles for the chosen representatives. -/
structure Exact (C : Associated.{0} S.G) (D : Associated.{0} U.G)
    (Z : d.Integrals γ π J μ) (P Q : MarkedCycle) : Prop where
  first : Reading C d.first (Z.I.source.step 1) (γ.twist π) ⟨P,P,P⟩ P
  second : Reading D d.second Z.I.left ((Symplectic.target d.first).onQuotient
    (Z.I.source.step 1)) ⟨Q,Q,Q⟩ Q

private theorem identify_three {v : MarkedCycle} (h : a.agree v) : a = ⟨v,v,v⟩ := by
  obtain ⟨x,y,z⟩ := a
  change x = v ∧ y = v ∧ z = v at h
  rw [h.1,h.2.1,h.2.2]

omit [IsTopologicalAddGroup V] in
theorem achieve (h : d.Cycles γ C D π J μ a b P Q)
    (ha : a.agree P) (hb : b.agree (Q a.integral))
    (geo : d.Bounds γ C D π J μ P Q) (Z : d.Integrals γ π J μ) (r : d.Verified γ Z) :
    d.Exact γ C D Z P (Q P) := by
  obtain ⟨Z₀,ha₀,hb₀⟩ := h
  have hA := d.transfer_first γ Z₀ Z ha₀.integral
  have hB := d.transfer_second γ Z₀ Z hb₀.integral
  obtain ⟨_,_,_,vr⟩ := r
  obtain ⟨a',ra⟩ := geo.first.project (Z.I.source.step 1) vr.first
  have u := ra.upper.bounded _ _ vr.first
  have ea : a'.agree P := Comparison.exact u ((C.unique ra.integral hA).trans ha.1)
  obtain ⟨b',rb⟩ := (geo.next Z a' ra.integral u vr.tests.2.1).project Z.I.left vr.last
  have eB := (D.unique rb.integral hB).trans hb.1
  rw [ha.1,← ea.1] at eB
  have eb : b'.agree (Q a'.integral) := Comparison.exact (rb.upper.bounded _ _ vr.last) eB
  rw [identify_three eb,ea.1] at rb
  exact ⟨identify_three ea ▸ ra,rb⟩

end ClassicalGroup.Diagram

namespace ClassicalGroup.Diagram
variable {A S U R : ClassicalGroup} {l m n : ℕ} (d : Diagram S A U R l m n)
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]
variable (γ : UnitaryCharacter A.G)
variable (Z : d.Integrals γ π J μ)

def Estimates : Prop :=
  d.Verified γ Z ∧
    Bounded U.native.geometry U.sig.kind.mult
      (Symplectic.corrected U.sig S.sig (Symplectic.corrected S.sig A.sig μ)) U.native.profile
      ((Symplectic.target d.second).onQuotient Z.I.left) (Pairing.reduce Z.I.left.form)

theorem estimates (h : d.Phases) (hm : Margins S.sig A.sig U.sig μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) :
    Nonempty (d.Integrals γ π J μ) ∧ ∀ Z : d.Integrals γ π J μ, d.Estimates γ Z := by
  obtain ⟨hn,ha⟩ := d.all_integrals γ h hm hπ hb
  exact ⟨hn,fun Y ↦ ⟨ha Y,d.second_bound γ Y hm⟩⟩

end ClassicalGroup.Diagram

namespace ClassicalGroup.Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]

variable (F : Family A U R s xs q)

/-- The same signature indexes the oscillators, the input character, both
averages and the two cycle formulas. -/
def Outputs (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ) (v : MarkedCycle) :=
  ∀ k : Cases s xs, Nonempty ((F.d k).Integrals (F.γ k) π J μ) ∧
    ∀ Z : (F.d k).Integrals (F.γ k) π J μ,
      (F.d k).Estimates (F.γ k) Z ∧
      (F.d k).Exact (F.γ k) (F.C k) F.D Z
        (formula s xs q k.val.1 (SectionTen.source v k.val.2))
        (secondMap s xs q k.val.1 (formula s xs q k.val.1 (SectionTen.source v k.val.2)))

theorem Measured.outputs {F : Family A U R s xs q} (r : F.Measured π J μ v)
    (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (geo : F.UpperBounds π J μ v) : F.Outputs π J μ v := by
  obtain ⟨a,b,u,hd⟩ := r
  have he := hd.equalities h hv
  intro k
  obtain ⟨hn,ht⟩ := (F.d k).estimates (F.γ k) (F.phase k)
    (Margins.of_split (F.split h hv k) hμ) hπ hb
  obtain ⟨ha,hb'⟩ := he k.val k.property
  exact ⟨hn,fun Z ↦ ⟨ht Z,(F.d k).achieve (F.γ k) (u k) ha hb' (geo k) Z (ht Z).1⟩⟩

theorem actual (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (geo : F.UpperBounds π J μ v)
    (k : Cases s xs) (hd : F.PrincipalData π J v) : F.Outputs π J μ v :=
  (F.measure h hv hπ hb hμ geo k hd).outputs h hv hπ hb hμ geo

end ClassicalGroup.Family

end BMSZ.Analysis.SectionTen.InductionStep

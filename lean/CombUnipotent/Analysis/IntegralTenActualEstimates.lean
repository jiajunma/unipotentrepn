import CombUnipotent.Analysis.IntegralTenActualKernel

/-! # Both coefficient estimates and all four tests on specified averages -/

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

/-- The complete analytic assertion is made about the chosen integral,
including both projections and the isomorphism in (7.7). -/
def Verified (Z : d.Integrals γ π J μ) : Prop :=
  ∃ (X : Product l m ≃L[ℂ] Model n) (hX : Splits X d.ambient d.first d.second d.j d.ι)
      (D : Controlled (TensorIdentification.coeff X d.ambient)
        (ambientRate S.sig A.sig U.sig (R := R.sig) R.native.coord S.native.coord)),
    Conclusions X Z hX D S.native.geometry A.native.geometry R.native.geometry
      S.native.profile R.native.profile

theorem all_integrals (h : d.Phases) (hm : Margins S.sig A.sig U.sig μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) :
    Nonempty (d.Integrals γ π J μ) ∧ ∀ Z : d.Integrals γ π J μ, d.Verified γ Z := by
  have := S.right
  have := A.right
  have := S.σfinite
  have := A.σfinite
  obtain ⟨X,hX,Z,D,_⟩ := (d.normalization h).proposition_7_4 S.native.geometry
    A.native.geometry R.native.geometry hm (γ.strong π hπ) (pairing hb) ((γ.bounded π J).mpr hb)
  refine ⟨⟨Z⟩,fun Z' ↦ ⟨X,hX,D,?_⟩⟩
  exact Z'.conclusions X hX D S.native.geometry A.native.geometry R.native.geometry hm
    d.signature (S.native.haar S.dg) (A.native.haar A.dg) S.native.hc A.native.hc R.native.hc

end ClassicalGroup.Diagram

namespace ClassicalGroup

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  {O : Oscillator (R.G × S.G) n} {j : A.G →* R.G} {ι : U.G →* R.G}
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
variable {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))} {c : ℝ}
  (D : DualPair S.native.defining A.native.defining B)
  (hd : A.sig.kind = S.sig.kind.dual)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)

include D hd hπ hb

theorem specified_evaluations (hμ : 0 < first S.sig A.sig μ)
    {Q : A.G → Pairing E V} (I : MatrixIntegral A.dg Q (fun g ↦ B.coeff (1,g)) p q c)
    (hQ : ∀ g x u, Q g x u = J (π g x) u) :
    Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
      ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) := by
  have eq : Q = coefficients π J :=
    funext fun g ↦ LinearMap.ext fun x ↦ LinearMap.ext fun u ↦ hQ g x u
  subst Q
  exact (specified D hd hπ hb hμ I).2.2

end ClassicalGroup

namespace ClassicalGroup.Diagram
variable {A S U R : ClassicalGroup} {l m n : ℕ} (d : Diagram S A U R l m n)
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]
variable (γ : UnitaryCharacter A.G)
variable (Z : d.Integrals γ π J μ)

theorem second_margin (h : Margins S.sig A.sig U.sig μ) :
    0 < ActualMargins.first U.sig S.sig (Symplectic.corrected S.sig A.sig μ) := by
  have ht := (second_iff S.sig A.sig U.sig μ 0).mpr
    ⟨h.middle,by rw [add_zero]; exact h.joint⟩
  unfold ActualMargins.first
  linarith

omit [IsTopologicalAddGroup V] [FirstCountableTopology E] in
theorem second_bound (h : Margins S.sig A.sig U.sig μ) :
    Bounded U.native.geometry U.sig.kind.mult
      (Symplectic.corrected U.sig S.sig (Symplectic.corrected S.sig A.sig μ)) U.native.profile
      ((Symplectic.target d.second).onQuotient Z.I.left) (Pairing.reduce Z.I.left.form) := by
  have hb := Z.first_bound (A.native.haar A.dg) h S.native.hc A.native.hc S.native.geometry
  exact specified_evaluations d.D' h.last
    (integral_strong d.first (Z.I.source.step 1)) hb (second_margin h) Z.I.left Z.coefficient

end ClassicalGroup.Diagram

end BMSZ.Analysis.SectionTen.InductionStep

import CombUnipotent.Analysis.NativeRallisSupport

/-!
# The paired reverse quotient in JAMS (7.7) on each Rallis summand

The left and right quotient actions are intertwined simultaneously. All
characters, including both determinant choices, use the same normalized
projection. We keep ordinary and strengthened convergence separate.
-/

noncomputable section
namespace BMSZ.Analysis.QuotientDual

variable {G E F X U V Y : Type*} [Group G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {a : G →* (E →L[ℂ] E)} {b : G →* (F →L[ℂ] F)} {c : G →* (X →L[ℂ] X)}
  {r : G →* (U →L[ℂ] U)} {s : G →* (V →L[ℂ] V)} {t : G →* (Y →L[ℂ] Y)}
  {J : Pairing E U} {L : Pairing F V} {M : Pairing X Y}

def PairedEquiv.trans (e : PairedEquiv a r J b s L) (f : PairedEquiv b s L c t M) :
    PairedEquiv a r J c t M where
  left := e.left.trans f.left
  right := e.right.trans f.right
  value x y := (f.value _ _).trans (e.value x y)
  act g x := (congrArg f.left (e.act g x)).trans (f.act _ _)
  dual g x := (congrArg f.right (e.dual g x)).trans (f.dual _ _)

end BMSZ.Analysis.QuotientDual

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory RootDensity Symplectic Heisenberg QuotientDual
open Symplectic.Two ActualMargins TensorIdentification Sharp
open Theory Theory.GoodIntegral OscillatorChoice.Rallis
open BMSZ.Analysis.SectionTen.Moment
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2

variable {S A U R : ClassicalGroup} {l m n k κ : ℕ}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [ContinuousSMul ℂ E] {μ ε : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Diagram
variable (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)
  (h : Appears S.sig A.sig U.sig k κ)

/-- The two orders on the full Rallis quotient and its conjugate. -/
def RallisOrders (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ ε : ℝ) : Prop :=
  d.AtLevel π J μ ε ∧
  ∃ a b c, ∃ I : d.ScalarIntegral p a b c, 0 < c ∧
    Projects (d.linearOscillator p) I (unitRep S.linearPart) ∧ d.ScalarComparison p h I ∧
    ∀ γ : UnitaryCharacter A.G,
      ConvergentPair A.native.geometry R.native.geometry A.sig.kind.mult U.sig.dim
        A.native.profile R.native.profile (γ.twist π) J (residual d.ambient)
        (conjugatePair (Average.haar d h)) ∧
      ∀ Z : d.Integrals γ π J μ,
        ∃ (X : Product l m ≃L[ℂ] Model n) (hX : Splits X d.ambient d.first d.second d.j d.ι)
          (D : Controlled (TensorIdentification.coeff X d.ambient)
            (ambientRate S.sig A.sig U.sig (R := R.sig) R.native.coord S.native.coord)),
          Conclusions X Z hX D S.native.geometry A.native.geometry R.native.geometry
            S.native.profile R.native.profile ∧
          let M := Z.I.ambient D hX.first (laws X d.ambient d.j)
          Nonempty (PairedEquiv M.left M.right (Pairing.reduce (Z.I.target.form 1))
            (residual d.ambient) (conjugateAction (residual d.ambient))
            (conjugatePair (Average.haar d h)))

omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem rallis_orders (ha : Admissible R.dk R.native.K.subtype (residual d.ambient))
    (b : d.BothOrders p π J μ ε) : d.RallisOrders p h π J μ ε := by
  obtain ⟨t,_,a,b,c,I,hc,hp,hI⟩ := b
  have e := d.scalar_comparison p h I ha
  obtain ⟨f⟩ := e.2.2
  refine ⟨t,a,b,c,I,hc,hp,e,fun γ ↦ ⟨?_,fun Z ↦ ?_⟩⟩
  · obtain ⟨α,β,he,h₁,h₂⟩ := (hI γ).1
    exact ⟨α,β,he,h₁,f.pull_bound h₂⟩
  obtain ⟨X,hX,D,H,⟨g⟩⟩ := (hI γ).2 Z
  exact ⟨X,hX,D,H,⟨g.trans f.symm⟩⟩

/-- The lesser size in (d) allows the increment at the ordinary threshold. -/
theorem orders_of_summand {L : LocalData} [LocalAssumptions L]
    (hd : 0 < S.sig.dim → (d.scalarPair p).howePair ∈ L.howePairs)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(κ : ℝ) - 1 < μ) :
    d.RallisOrders p h π J μ 0 ∧
    (S.sig.dim + 2 = k ∨ strictExtra S.sig.kind κ < μ →
      d.RallisOrders p h π J μ S.sig.kind.extra) := by
  obtain ⟨ho,hx⟩ := d.estimates_of_summand (OscillatorChoice.phases p) hπ h hb hμ
  have hm := (h.margins hμ).1.middle
  have a := d.rallis_admissible p h hd
  exact ⟨d.rallis_orders p h a (d.both_orders p hm ho),
    fun t ↦ d.rallis_orders p h a (d.both_orders p hm (hx t))⟩

end Diagram
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

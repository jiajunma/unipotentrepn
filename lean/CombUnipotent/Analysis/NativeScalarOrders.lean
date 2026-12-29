import CombUnipotent.Analysis.NativeScalarMap

/-! # The scalar star quotient with every compatible normalization -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
open MeasureTheory RootDensity Symplectic Heisenberg QuotientDual
open Symplectic.Two ActualMargins TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {P : SchrödingerPair S A} {B : Block.System A U R}
  (F : Doubling P B)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable [ContinuousSMul ℂ E]
  {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V} {μ : ℝ} {ε : ℝ}

/-- In addition to both integration orders we require the explicit map
for every choice of scalar integral and every extension of (7.3). -/
def ScalarOrders (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ ε : ℝ) : Prop :=
  F.d.BothOrders F.standard π J μ ε ∧
  ∀ {a b c} (I : F.d.ScalarIntegral F.standard a b c) (γ : UnitaryCharacter A.G),
    ConvergentPair A.native.geometry R.native.geometry A.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile (γ.twist π) J (F.scalarAction I) (Pairing.reduce I.form) ∧
    (∃ r s d, 0 ≤ d ∧ Nonempty (F.ScalarStar I (γ.twist π) J r s d)) ∧
    ∀ (Z : F.d.Integrals γ π J μ) {r s d} (L : F.ScalarStar I (γ.twist π) J r s d),
      F.ScalarMap I Z L

theorem scalar_orders (hπ : ∀ x, Continuous fun g ↦ π g x)
    (h : F.d.BothOrders F.standard π J μ ε) : F.ScalarOrders π J μ ε := by
  refine ⟨h,?_⟩
  intro a b c I γ
  have rev (Z : F.d.Integrals γ π J μ) : F.d.Reverse F.standard I Z := by
    obtain ⟨X,hX,D,H⟩ := ((h.1 γ).2.2 Z).1.1
    let M := Z.I.ambient D hX.first (laws X F.d.ambient F.d.j)
    exact ⟨X,hX,D,H,⟨(F.d.scalar_equiv F.standard X M I).choose⟩⟩
  have hc : ConvergentPair A.native.geometry R.native.geometry A.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile (γ.twist π) J (F.scalarAction I) (Pairing.reduce I.form) := by
    obtain ⟨Z⟩ := (h.1 γ).2.1
    obtain ⟨X,hX,D,H,⟨e⟩⟩ := rev Z
    obtain ⟨α,β,ha,hb,hc⟩ := H.tests.2.2.2
    rw [F.d.src,Kind.dual_mult]
    exact ⟨α,β,ha,hb,e.bounded.mp hc⟩
  exact ⟨hc,F.scalar_star_exists I (γ.strong π hπ) hc,
    fun Z _ _ _ L ↦ F.scalar_map I Z L (rev Z)⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling

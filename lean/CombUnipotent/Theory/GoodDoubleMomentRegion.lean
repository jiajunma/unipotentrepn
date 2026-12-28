import CombUnipotent.Theory.GoodDoubleMomentRate

/-! # The two Haar orders and all positive weights below total cost two -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open Symplectic.Two

variable {S A U : ClassicalGroup} {l m : ℕ} {B : Oscillator (S.G × A.G) l}
    {C : Oscillator (U.G × S.G) m} {μ θ φ : ℝ}
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
    (Z : Two.Averages S.dg A.dg π J B C S.sig A.sig U.sig S.native.coord
      A.native.coord μ A.native.profile)

/-- A weight region common to the main summands and to the smaller terms. -/
structure Region (θ φ : ℝ) : Prop where
  source : 0 ≤ θ
  middle : 0 ≤ φ
  total : θ + φ < 2

/-- Exponential moments on the joint space and on every slice of either projection. -/
def OnRegion : Prop := ∀ θ φ, Region θ φ →
  All S.dg A.dg (exponent S A θ φ) Z.Ω.integrand

/-- Both iterated integrals and the quotient forms use the very same completed tensors. -/
def BothOrders [PolynormableSpace ℂ E] [FirstCountableTopology E] : Prop :=
  ∀ x y,
    let f := fun z ↦ Z.Ω.integrand z x y
    let u := ∫ z, f z ∂S.dg.prod A.dg
    Integrable f (S.dg.prod A.dg) ∧
    (∀ h, Integrable (fun g ↦ f (h,g)) A.dg) ∧
    (∀ g, Integrable (fun h ↦ f (h,g)) S.dg) ∧
    Integrable (fun h ↦ ∫ g, f (h,g) ∂A.dg) S.dg ∧
    Integrable (fun g ↦ ∫ h, f (h,g) ∂S.dg) A.dg ∧
    u = (∫ h, ∫ g, f (h,g) ∂A.dg ∂S.dg) ∧
    u = (∫ g, ∫ h, f (h,g) ∂S.dg ∂A.dg) ∧
    u = Z.I.left.form (Z.I.fromLeft x) (Z.I.fromLeftDual y) ∧
    u = Z.I.right.form (Z.I.fromRight x) (Z.I.fromRightDual y)

theorem OnRegion.orders [PolynormableSpace ℂ E] [FirstCountableTopology E]
    (h : OnRegion Z) : BothOrders Z := by
  have := S.σfinite
  have := A.σfinite
  have m := h 0 0 ⟨le_rfl,le_rfl,by norm_num⟩
  obtain ⟨hl,hr,_⟩ := Z.agreement
  intro x y
  have hi := Z.Ω.absolute x y
  refine ⟨hi,?_,?_,hi.integral_prod_left,hi.integral_prod_right,integral_prod _ hi,
    integral_prod_symm _ hi,hl x y,hr x y⟩
  · intro a
    obtain ⟨w⟩ := m.first a
    simpa only [exponent,mul_zero,zero_mul,add_zero,Real.exp_zero,Complex.ofReal_one,
      one_mul] using w.complex x y
  intro g
  obtain ⟨w⟩ := m.reverse g
  simpa only [exponent,mul_zero,zero_mul,add_zero,Real.exp_zero,Complex.ofReal_one,
    one_mul] using w.complex x y

end BMSZ.Theory.GoodDoubleMoment

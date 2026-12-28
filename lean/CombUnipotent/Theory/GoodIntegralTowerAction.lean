import CombUnipotent.Theory.GoodIntegralActBound
import CombUnipotent.Theory.GoodIntegralTowerIndependent

/-! # Haar products on the original action and its prescribed determinant twist -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {a : T.A} {v : MarkedCycle}
variable {S : Stage} {u : Position C S s z} {h : OrbitInput S.rows (root s)}
  {t : Labels S.rows s z} {Y : Action (T.G s z)}


namespace Actual
open TowerBounds Filter Topology
variable (W : Actual u h t a Y)

/-- Absolute integration and independent compact cutoffs of the
original matrix coefficient for every elementary expansion. -/
def Products : Prop :=
  ∀ x y f, Expansion W.plan W.R.p x y f →
    ∃ F L, Joint W.plan W.R.p x y F L ∧
      (∀ g : S.G, Integrable (L.K (W.move g)) L.space.μ ∧
        W.form.B (u.pull Y g (W.data.i y)) (W.data.i x) =
          S.det g ^ t.2.val * ∫ a, L.K (W.move g) a ∂L.space.μ) ∧
      (∀ θ : ℝ, 0 ≤ θ → S.rows.length * θ < (W.plan.obj W.R.p).sig.kind.delta →
        L.Bounded θ) ∧
      ∀ (D : Set S.G), IsCompact D →
        ∀ {ι : Type} {l : Filter ι} {r : ι → ℝ} {s : ι → List ℝ}, Tendsto r l atTop →
          (∀ᶠ i in l, (s i).length = S.rows.length ∧ ∀ z ∈ s i, r i ≤ z) →
          TendstoUniformlyOn (fun i g ↦ S.det g ^ t.2.val * F (s i) (W.move g))
            (fun g ↦ W.form.B (u.pull Y g (W.data.i y)) (W.data.i x)) l D

theorem products : W.Products := by
  intro x y f hf
  obtain ⟨F,hF⟩ := hf.process
  obtain ⟨L,hL⟩ := joint_exists hF
  refine ⟨F,L,hL,fun g ↦ ⟨hL.absolute _,?_⟩,fun θ hθ hd ↦ hL.bounded hθ hd,?_⟩
  · rw [hL.value,W.matrix]
  intro D hk ι l r s hr hs
  have hm : Continuous W.move := (coordinate_homeomorphism u W.R.position W.rows).1
  have hl := independent hF hr hs (hk.image hm)
  rw [Metric.tendstoUniformlyOn_iff] at hl ⊢
  intro ε hε
  filter_upwards [hl ε hε] with i hi
  intro g hg
  have e := hi (W.move g) ⟨g,hg,rfl⟩
  rw [dist_eq_norm] at e
  rw [W.matrix,dist_eq_norm,← mul_sub,norm_mul,norm_pow,
    show ‖S.det g‖ = 1 from (FinalTwist.determinant S).unit g,one_pow,one_mul]
  exact e

end Actual
end BMSZ.Theory.GoodIntegral

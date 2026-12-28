import CombUnipotent.Theory.GoodIntegralTowerStep

/-! # Absolute convergence for the product underlying every iterated expansion -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

variable (M : LiftPlan)

/-- The same vectors define the finite integrations and the product
integrand. No choice of an auxiliary integrable kernel is involved. -/
inductive Joint : {xs : DualPart} → (p : Paint xs) → (M.rep p).E → (M.rep p).E →
    (List ℝ → (M.obj p).G → ℂ) → Kernel (M.obj p) xs.length → Prop
  | initial (p : Paint []) (x u : (M.rep p).E) :
      Joint p x u (fun _ h ↦
        let L := (M.seed p).choose_spec.2.choose
        L.character.val h * L.coord u * conj (L.coord x))
        (Kernel.initial _ (chain M p) x u)
  | next {xs : DualPart} {n : ℕ} (p : Paint (n :: xs))
      {x u : (M.rep p.tail).E} (y v : Model (M.next p).l)
      {F : List ℝ → (M.obj p.tail).G → ℂ} {L : Kernel (M.obj p.tail) xs.length}
      (ih : Joint p.tail x u F L) :
      Joint p (vector (M.next p) x y) (vector (M.next p) u v)
        (finiteNext M p F y v) (L.next (M.next p) y v)

variable {M} {xs : DualPart} {p : Paint xs} {x u : (M.rep p).E}
    {F : List ℝ → (M.obj p).G → ℂ} {L : Kernel (M.obj p) xs.length}

theorem joint_exists (h : Process M p x u F) : ∃ L, Joint M p x u F L := by
  induction h with
  | initial q x u => exact ⟨_,.initial q x u⟩
  | next q y v _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.next q y v h⟩

theorem Joint.process (h : Joint M p x u F L) : Process M p x u F := by
  induction h with
  | initial q x u => exact .initial q x u
  | next q y v _ ih => exact .next q y v ih

theorem Joint.bounded (h : Joint M p x u F L) {θ : ℝ} (hθ : 0 ≤ θ)
    (hd : xs.length * θ < (M.obj p).sig.kind.delta) : L.Bounded θ := by
  induction h with
  | initial q x u => exact Kernel.initial_bounded _ _ _ _
  | @next ys n q x u y v F L _ ih =>
    refine Kernel.next_bounded _ _ _ _ hθ hd (ih ?_)
    rw [dual_delta (M.next q).descent]
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ ys.length)) hθ).trans_lt hd

theorem Joint.absolute (h : Joint M p x u F L) (g : (M.obj p).G) :
    Integrable (L.K g) L.space.μ := by
  obtain ⟨_,hL⟩ := h.bounded le_rfl (by rw [mul_zero]; exact Kind.delta_pos _)
  rw [← integrable_norm_iff (L.K_meas g).aestronglyMeasurable]
  have z : L.moment 0 g = fun a ↦ ‖L.K g a‖ := by
    funext a
    simp [Kernel.moment]
  exact z ▸ (hL g).1

end BMSZ.Theory.GoodIntegral.TowerBounds

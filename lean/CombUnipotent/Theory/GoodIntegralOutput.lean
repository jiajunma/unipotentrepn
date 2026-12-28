import CombUnipotent.Theory.GoodIntegralTransfer
import CombUnipotent.Unitary.Whittaker

/-! # Coefficients on the representation at a fixed packet label -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open Orbit
variable {S : Stage} {X : Smooth S} {G : Type} [Group G] {Y : Action G} {e : Fin 2}

namespace Transport

variable (D : Transport X e Y) (w : Witness X)

include D w in
theorem unitary : UnitaryLift.Unitarizable Y :=
  ⟨D.form w,D.continuous w,D.positive w,D.invariant w⟩

theorem growth :
    ∃ (U : Coord S.sig.rank → ℝ) (r t : Seminorm ℂ Y.V), Continuous r ∧ Continuous t ∧
      IsBounded S.sig.kind.mult S.order S.native.profile U ∧
      ∀ g x y, ‖(D.form w).B (Y.act (D.group g) y) x‖ ≤
        r y * t x * U (S.native.coord g) := by
  obtain ⟨U,r,t,hr,ht,hu,h⟩ := GoodIntegral.growth w
  refine ⟨U,r.comp D.i.symm.toLinearMap,t.comp D.i.symm.toLinearMap,
    hr.comp D.i.symm.continuous,ht.comp D.i.symm.continuous,hu,?_⟩
  intro g x y
  obtain ⟨x,rfl⟩ := D.i.surjective x
  obtain ⟨y,rfl⟩ := D.i.surjective y
  rw [D.coefficient_eq,norm_mul,det_norm,one_mul]
  change _ ≤ r (D.i.symm (D.i y)) * t (D.i.symm (D.i x)) * _
  rw [D.i.symm_apply_apply,D.i.symm_apply_apply]
  exact h g x y

end Transport

variable (M : LiftPlan) {xs : DualPart} {n : ℕ} (p : Paint (n :: xs))
  (D : Transport (M.rep p) e Y)

theorem order_at :
    let S := M.obj p
    let A := M.obj p.tail
    ∃ (U : Coord S.sig.rank → ℝ) (r t : Seminorm ℂ Y.V), Continuous r ∧ Continuous t ∧
      IsBounded S.sig.kind.mult (A.sig.dim - S.sig.kind.nu S.sig.dim) S.native.profile U ∧
      ∀ g x y, ‖(D.form (chain M p)).B (Y.act (D.group g) y) x‖ ≤
        r y * t x * U (S.native.coord g) := by
  dsimp only
  rw [← (M.next p).descent.order]
  exact D.growth (chain M p)

theorem formula_at (h : (M.obj p).G) (x u : (M.rep p.tail).E)
    (y v : Model (M.next p).l) :
    Integrable (integrand (M.next p) (chain M p.tail) h x y u v) (M.obj p.tail).dg ∧
      (D.form (chain M p)).B (Y.act (D.group h) (D.i (vector (M.next p) u v)))
        (D.i (vector (M.next p) x y)) =
        (M.obj p).det h ^ e.val * (M.next p).after.val h *
          ∫ g, integrand (M.next p) (chain M p.tail) h x y u v g ∂(M.obj p.tail).dg := by
  obtain ⟨ha,hm⟩ := formula M p h x u y v
  exact ⟨ha,by erw [D.coefficient_eq,hm,mul_assoc]⟩

theorem strict_at (x : (M.rep p.tail).E) (y : Model (M.next p).l) :
    0 < (∫ g, integrand (M.next p) (chain M p.tail) 1 x y x y g ∂(M.obj p.tail).dg).re ↔
      D.i (vector (M.next p) x y) ≠ 0 := by
  obtain ⟨I⟩ := integral M p
  erw [ne_eq,map_eq_zero_iff D.i D.i.injective]
  exact (step M p I).strict _ _

end BMSZ.Theory.GoodIntegral

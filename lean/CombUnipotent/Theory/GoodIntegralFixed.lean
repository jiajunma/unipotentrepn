import CombUnipotent.Theory.GoodIntegralLabels

/-! # The Haar formula and its order in the original group coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {a : T.A} {v : MarkedCycle}

namespace Representative

theorem seed (R : Representative M C [] s z a v) (h : (M.obj R.p).G)
    (x y : (M.rep R.p).E) :
    let L := (M.seed R.p).choose_spec.2.choose
    R.form.B ((T.rep s z a).act (R.position.group h) (R.transport.i y)) (R.transport.i x) =
      (M.obj R.p).det h ^ R.e.val * (L.character.val h * L.coord y * conj (L.coord x)) := by
  rw [R.matrix,scalar]

variable {n : ℕ} (R : Representative M C (n :: xs) s z a v)

abbrev tensor (x : (M.rep R.p.tail).E) (y : Model (M.next R.p).l) :=
  R.transport.i (vector (M.next R.p) x y)

theorem formula (h : (M.obj R.p).G) (x u : (M.rep R.p.tail).E)
    (y w : Model (M.next R.p).l) :
    let A := M.obj R.p.tail
    let F := integrand (M.next R.p) (chain M R.p.tail) h x y u w
    Integrable F A.dg ∧
      R.form.B ((T.rep s z a).act (R.position.group h) (R.tensor u w)) (R.tensor x y) =
        (M.obj R.p).det h ^ R.e.val * (M.next R.p).after.val h * ∫ g, F g ∂A.dg := by
  rw [← R.coordinates]
  exact formula_at M R.p R.transport h x u y w

theorem order :
    let S := M.obj R.p
    let A := M.obj R.p.tail
    let Y := T.rep s z a
    ∃ (U : Coord S.sig.rank → ℝ) (r t : Seminorm ℂ Y.V), Continuous r ∧ Continuous t ∧
      IsBounded S.sig.kind.mult (A.sig.dim - S.sig.kind.nu S.sig.dim) S.native.profile U ∧
      ∀ g x y, ‖R.form.B (Y.act (R.position.group g) y) x‖ ≤
        r y * t x * U (S.native.coord g) := by
  rw [← R.coordinates]
  exact order_at M R.p R.transport

theorem strict (x : (M.rep R.p.tail).E) (y : Model (M.next R.p).l) :
    let F := integrand (M.next R.p) (chain M R.p.tail) 1 x y x y
    0 < (∫ g, F g ∂(M.obj R.p.tail).dg).re ↔ R.tensor x y ≠ 0 :=
  strict_at M R.p R.transport x y

theorem positive :
    ∃ x y, Elementary M R.p.tail x ∧ x ≠ 0 ∧ R.tensor x y ≠ 0 ∧
      0 < (R.form.B (R.tensor x y) (R.tensor x y)).re := by
  obtain ⟨x,y,he,hx,h⟩ := GoodIntegral.positive M R.p
  have hz := (R.strict x y).mp h
  refine ⟨x,y,he,hx,hz,?_⟩
  simpa only [one_mul,Hermitian.val] using R.definite (R.tensor x y) Submodule.mem_top hz

end Representative

end BMSZ.Theory.GoodIntegral

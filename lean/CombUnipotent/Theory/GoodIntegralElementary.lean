import CombUnipotent.Theory.GoodIntegralSeries

/-! # Elementary representatives across the complete row induction -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

variable (M : LiftPlan) {xs : DualPart} {n : ℕ}

/-- One oscillator vector at every step, starting on the scalar line. -/
def Elementary : {ys : DualPart} → (p : Paint ys) → (M.rep p).E → Prop
  | [], _, _ => True
  | _ :: _, p, z => ∃ x y, Elementary p.tail x ∧ vector (M.next p) x y = z

theorem extend (p : Paint xs) (P : (M.rep p).E → Prop)
    (hc : IsClosed {u | P u}) (hp : ∀ x, Elementary M p x → P x)
    (ha : ∀ x y, P x → P y → P (x+y)) : ∀ z, P z := by
  induction xs with
  | nil => exact fun z ↦ hp z (by rw [Elementary]; trivial)
  | cons n xs ih =>
    intro z
    refine induction (M.next p) (P := P) z hc ?_ ha
    intro x y
    apply ih p.tail (fun x ↦ P (vector (M.next p) x y)) _ _ _ x
    · exact hc.preimage (class_continuous.comp (continuous_id.prodMk continuous_const))
    · intro u hu
      exact hp _ ⟨u,y,hu,rfl⟩
    · intro u v hu hv
      rw [vector,map_add,LinearMap.add_apply]
      exact ha _ _ hu hv

theorem nonzero (p : Paint xs) : ∃ z, Elementary M p z ∧ z ≠ 0 := by
  have := (M.result p).nonzero
  obtain ⟨z,hz⟩ := exists_ne (0 : (M.rep p).E)
  by_contra! he
  exact hz (extend M p (· = 0) isClosed_singleton he
    (fun _ _ hx hy ↦ by rw [hx,hy,add_zero]) z)

variable (p : Paint (n :: xs))

theorem integral : Nonempty ((M.next p).Integral (chain M p.tail)) := (M.integral p _).1

theorem positive : ∃ x y, Elementary M p.tail x ∧ x ≠ 0 ∧
    0 < (∫ g, integrand (M.next p) (chain M p.tail) 1 x y x y g ∂(M.obj p.tail).dg).re := by
  obtain ⟨z,hz,h⟩ := nonzero M p
  rw [Elementary] at hz
  obtain ⟨x,y,he,rfl⟩ := hz
  obtain ⟨I⟩ := integral M p
  refine ⟨x,y,he,?_,((step M p I).strict _ _).mpr h⟩
  rintro rfl
  exact h (by rw [vector,map_zero]; rfl)

end BMSZ.Theory.GoodIntegral

import CombUnipotent.Theory.GoodIntegralUniform

/-! # Iterated integrals starting at the scalar line -/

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

def factor (p : Paint (n :: xs)) (f : (M.obj p.tail).G → ℂ) (h : (M.obj p).G)
    (y v : Model (M.next p).l) (g : (M.obj p.tail).G) : ℂ :=
  (M.next p).before.val g * f g * (M.next p).Ω.coeff (h,g) v (bar y)

/-- The test functions use only scalar coordinates, characters, oscillator
coefficients and row Haar measures. Integrability is required at each step. -/
inductive Expansion : {ys : DualPart} → (p : Paint ys) →
    (M.rep p).E → (M.rep p).E → ((M.obj p).G → ℂ) → Prop
  | initial (p : Paint []) (x u : (M.rep p).E) :
      Expansion p x u (fun g ↦
        let L := (M.seed p).choose_spec.2.choose
        L.character.val g * L.coord u * conj (L.coord x))
  | next {ys : DualPart} {m : ℕ} (p : Paint (m :: ys))
      {x u : (M.rep p.tail).E} (y v : Model (M.next p).l) {f : (M.obj p.tail).G → ℂ}
      (recursion : Expansion p.tail x u f)
      (absolute : ∀ h, Integrable (factor M p f h y v) (M.obj p.tail).dg) :
      Expansion p (vector (M.next p) x y) (vector (M.next p) u v)
        (fun h ↦ (M.next p).after.val h * ∫ g, factor M p f h y v g ∂(M.obj p.tail).dg)

theorem expansion (p : Paint xs) {x u : (M.rep p).E}
    (hx : Elementary M p x) (hu : Elementary M p u) :
    Expansion M p x u (fun g ↦ coefficient (chain M p) g x u) := by
  induction xs with
  | nil =>
    simp_rw [scalar]
    exact .initial p _ _
  | cons n xs ih =>
    rw [Elementary] at hx hu
    obtain ⟨x,y,hx,rfl⟩ := hx
    obtain ⟨u,v,hu,rfl⟩ := hu
    have h := fun h ↦ formula M p h x u y v
    rw [funext (fun g ↦ (h g).2)]
    exact .next p y v (ih p.tail hx hu) (fun g ↦ (h g).1)

variable {M} {p : Paint xs} {x u : (M.rep p).E} {f : (M.obj p).G → ℂ}

theorem Expansion.sound (h : Expansion M p x u f) :
    Elementary M p x ∧ Elementary M p u ∧
      ∀ g, coefficient (chain M p) g x u = f g := by
  induction h with
  | initial q x u =>
    rw [Elementary,Elementary]
    exact ⟨trivial,trivial,fun g ↦ scalar M q g x u⟩
  | @next ys m q x u y v f _ _ ih =>
    refine ⟨⟨x,y,ih.1,rfl⟩,⟨u,v,ih.2.1,rfl⟩,?_⟩
    intro g
    rw [← funext ih.2.2]
    exact (formula M q g x u y v).2

theorem Expansion.unique (h : Expansion M p x u f) {k : (M.obj p).G → ℂ}
    (hk : Expansion M p x u k) : f = k :=
  funext fun g ↦ (h.sound.2.2 g).symm.trans (hk.sound.2.2 g)

end BMSZ.Theory.GoodIntegral

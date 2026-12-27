import CombUnipotent.Theory.GoodIntegralElementary

/-! # Exact iterated coefficients and the order required by Theorem 10.9 -/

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

theorem scalar (p : Paint []) (g : (M.obj p).G) (x y : (M.rep p).E) :
    let L := (M.seed p).choose_spec.2.choose
    coefficient (chain M p) g x y = L.character.val g * L.coord y * conj (L.coord x) := by
  let L := (M.seed p).choose_spec.2.choose
  rw [initial]
  exact congrArg (· * conj (L.coord x)) (L.equivariant g y)

variable (p : Paint (n :: xs))

theorem formula (h : (M.obj p).G) (x u : (M.rep p.tail).E)
    (y v : Model (M.next p).l) :
    Integrable (integrand (M.next p) (chain M p.tail) h x y u v) (M.obj p.tail).dg ∧
      coefficient (chain M p) h (vector (M.next p) x y) (vector (M.next p) u v) =
        (M.next p).after.val h *
          ∫ g, integrand (M.next p) (chain M p.tail) h x y u v g ∂(M.obj p.tail).dg := by
  obtain ⟨I⟩ := integral M p
  exact ⟨absolute I h _ _ _ _,(step M p I).matrix h x y u v⟩

theorem order :
    let S := M.obj p
    let A := M.obj p.tail
    ∃ (U : Coord S.sig.rank → ℝ) (r t : Seminorm ℂ (M.rep p).E), Continuous r ∧ Continuous t ∧
      IsBounded S.sig.kind.mult (A.sig.dim - S.sig.kind.nu S.sig.dim) S.native.profile U ∧
      ∀ h x y, ‖coefficient (chain M p) h x y‖ ≤ r y * t x * U (S.native.coord h) := by
  dsimp only
  rw [← (M.next p).descent.order]
  exact growth (chain M p)

end BMSZ.Theory.GoodIntegral

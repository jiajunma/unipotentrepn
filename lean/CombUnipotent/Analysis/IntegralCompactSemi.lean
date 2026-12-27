import CombUnipotent.Analysis.IntegralCompactContinue

/-! # Continuation of the polynomial module law to the matrix cover -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable {E T : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup T] [Module ℂ T]
variable [FiniteDimensional ℂ V] (hc : Cycle.Covers s ρ)

theorem conjugation_matrix (s : PolarOrbit.Cover G Q) (a : Coordinate V) :
    MatrixMap s (fun g ↦ Moment.conjugate (s.rep g⁻¹) a) := by
  apply MatrixMap.basis
  intro L
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℂ (Module.End ℂ V)).surjective L
  have hm := MatrixMap.matrix s
  have h := (MatrixMap.pair (LinearMap.llcomp ℂ V V V) hm.inv
    (MatrixMap.pair (LinearMap.llcomp ℂ V V V) (MatrixMap.constant x) hm)).post a
  change MatrixMap s (fun g ↦ a ((s.rep g⁻¹).conj x))
  simp only [map_inv,LinearEquiv.conj_apply]
  simp only [map_inv] at h
  exact h

variable [Module (Poly V) E] [IsScalarTower ℂ (Poly V) E]
  (A : Coordinate V →ₗ[ℂ] Module.End ℂ E)
  (hA : ∀ a (x : E), (X (R := ℂ) a) • x = A a x)
  {D : G →* Module.End ℂ E}

include hc hA in
theorem extend_semi (hd : Algebraic s D)
    (he : ∀ k (p : Poly V) (x : E),
      D (ρ k) (p • x) = rename (Moment.conjugate (s.rep (ρ k)⁻¹)) p • D (ρ k) x)
    (g : G) (p : Poly V) (x : E) :
    D g (p • x) = rename (Moment.conjugate (s.rep g⁻¹)) p • D g x := by
  have hm (p : Poly V) {f : G → E} (hf : MatrixMap s f) :
      MatrixMap s (fun g ↦ rename (Moment.conjugate (s.rep g⁻¹)) p • f g) := by
    induction p using MvPolynomial.induction_on generalizing f with
    | C c =>
      simp only [rename_C]
      simp only [← algebraMap_eq,IsScalarTower.algebraMap_smul]
      exact (MatrixMap.constant c).smul hf
    | add p q hp hq =>
      simp only [map_add,add_smul]
      exact (hp hf).add (hq hf)
    | mul_X p a hp =>
      simp only [map_mul,mul_smul,rename_X,hA]
      exact hp (MatrixMap.pair A (conjugation_matrix s a) hf)
  exact continuation hc (hd _) (hm p (hd x)) (fun k ↦ he k p x) g

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage

import CombUnipotent.Analysis.IntegralFockContraction
import CombUnipotent.Analysis.IntegralPolarAverage

/-! # Averaging translated polynomials modulo the null cone ideal -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}

abbrev Functions (V : Type*) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V → ℂ

def evaluates (V : Type*) [AddCommGroup V] [Module ℂ V] : Poly V →ₗ[ℂ] Functions V where
  toFun p x := ev x p
  map_add' p q := funext fun _ ↦ map_add _ _ _
  map_smul' c p := funext fun x ↦ by
    change ev x (c • p) = c * ev x p
    rw [Algebra.smul_def,map_mul]
    simp [ev,algebraMap_eq]

omit [FiniteDimensional ℂ V] in
private theorem section_exists (V : Type*) [AddCommGroup V] [Module ℂ V] :
    ∃ A : Functions V →ₗ[ℂ] Poly V, ∀ p, evaluates V (A (evaluates V p)) = evaluates V p := by
  let e := evaluates V
  obtain ⟨a,ha⟩ := e.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨A,hA⟩ := a.exists_extend
  refine ⟨A,fun p ↦ ?_⟩
  have h : A (e p) = a (e.rangeRestrict p) := DFunLike.congr_fun hA (e.rangeRestrict p)
  exact (congrArg e h).trans (congrArg Subtype.val (DFunLike.congr_fun ha (e.rangeRestrict p)))

def translates (s : Cover G Q) (p : Poly V) (g : G) :=
  rename (conjugate (s.rep g⁻¹)) p

theorem translated (s : Cover G Q) (p : Poly V) :
    MatrixMap s (fun g ↦ evaluates V (translates s p g)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [translates,rename_C]; exact MatrixMap.constant _
  | add _ _ h h' =>
    have he (p q : Poly V) (g) : translates s (p+q) g = translates s p g + translates s q g :=
      map_add _ _ _
    simp only [he,map_add]
    exact h.add h'
  | mul_X p u h =>
    let J : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V →ₗ[ℂ] Functions V :=
      LinearMap.mk₂ ℂ (fun a b x ↦ u (a * x * b))
        (by intros; ext x; simp [add_mul])
        (by intros; ext x; simp)
        (by intros; ext x; simp [mul_add])
        (by intros; ext x; simp)
    have he (g : G) : evaluates V (translates s (p * X u) g) =
        evaluates V (translates s p g) * J (s.rep g⁻¹).toLinearMap (s.rep g).toLinearMap := by
      funext x
      change ev x (rename _ _) = ev x (rename _ _) * _
      rw [conjugate_eval,conjugate_eval,map_mul]
      congr 1
      rw [map_inv]
      exact eval_X _
    simp only [he]
    exact MatrixMap.pair (LinearMap.mul ℂ _) h
      (MatrixMap.pair J (MatrixMap.matrix s).inv (MatrixMap.matrix s))

theorem representative (s : Cover G Q) (p : Poly V) :
    ∃ f : G → Poly V, MatrixMap s f ∧ ∀ g x, ev x (f g) = ev ((s.rep g⁻¹).conj x) p := by
  obtain ⟨A,hA⟩ := section_exists V
  exact ⟨_,(translated s p).post A,fun g x ↦ (congrFun (hA _) x).trans (conjugate_eval _ _ _)⟩

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants

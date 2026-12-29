import CombUnipotent.AC.InnerMatrices
import CombUnipotent.AC.SkewAction
import CombUnipotent.Annihilator.Orbit

/-! # Trace identification and the two conjugation actions -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [FiniteDimensional ℂ V]


def traceMap (Q : ClassicalSpace V) : matrixLie Q →ₗ[ℂ] Dual ℂ (matrixLie Q) where
  toFun x := tracePoint Q x.val
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change LinearMap.trace ℂ V ((x.val + y.val) * z.val) =
      LinearMap.trace ℂ V (x.val * z.val) + LinearMap.trace ℂ V (y.val * z.val)
    rw [add_mul,map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change LinearMap.trace ℂ V ((c • x.val) * z.val) = c • LinearMap.trace ℂ V (x.val * z.val)
    rw [smul_mul_assoc,map_smul]

def traceEquiv (Q : ClassicalSpace V) : matrixLie Q ≃ₗ[ℂ] Dual ℂ (matrixLie Q) :=
  LinearEquiv.ofInjectiveOfFinrankEq (traceMap Q)
    (fun x y h ↦ Subtype.ext (Symbols.trace_inj (Q := Q) x.prop y.prop h))
    (by rw [Subspace.dual_finrank_eq])

def matrix (Q : ClassicalSpace V) : Dual ℂ (matrixLie Q) →ₗ[ℂ] Module.End ℂ V :=
  (matrixLie Q).subtype.comp (traceEquiv Q).symm.toLinearMap

theorem skew (ξ : Dual ℂ (matrixLie Q)) : matrix Q ξ ∈ Q.g :=
  ((traceEquiv Q).symm ξ).prop

theorem recover (ξ : Dual ℂ (matrixLie Q)) : tracePoint Q (matrix Q ξ) = ξ :=
  (traceEquiv Q).apply_symm_apply ξ

theorem retract {x : Module.End ℂ V} (hx : x ∈ Q.g) :
    matrix Q (tracePoint Q x) = x :=
  Symbols.trace_inj (Q := Q) (skew _) hx (recover _)

omit [FiniteDimensional ℂ V] in
theorem trace_action (f : Module.End ℂ (matrixLie Q)) (g : V ≃ₗ[ℂ] V)
    (h : ∀ y : matrixLie Q, (f y).val = g.conj y.val) (x : Module.End ℂ V) :
    (tracePoint Q x).comp f = tracePoint Q (g.symm.conj x) := by
  apply LinearMap.ext
  intro y
  change LinearMap.trace ℂ V (x * (f y).val) = LinearMap.trace ℂ V (g.symm.conj x * y.val)
  rw [h,← LinearMap.trace_conj' (g.symm.conj x * y.val) g]
  change _ = LinearMap.trace ℂ V (g.conj ((g.symm.conj x).comp y.val))
  rw [LinearEquiv.conj_comp,LinearEquiv.conj_conj_symm]
  rfl

/-- Skewness of the inverse conjugate follows from surjectivity on the Lie algebra. -/
theorem coadjoint {ξ η : Dual ℂ (matrixLie Q)} (h : η ∈ (data Q).coadjoint ξ) :
    ∃ g : V ≃ₗ[ℂ] V, matrix Q η = g.conj (matrix Q ξ) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg⟩ := inner (Q := Q) hf
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply g.conj.injective
    rw [← hg,← hg,he]
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hi ((traceEquiv Q).symm ξ)
  have he : g.symm.conj (matrix Q ξ) = z.val := by
    change g.symm.conj ((traceEquiv Q).symm ξ).val = z.val
    rw [← hz,hg,LinearEquiv.conj_symm_conj]
  refine ⟨g.symm,?_⟩
  have ht := trace_action f g hg (matrix Q ξ)
  rw [recover] at ht
  rw [ht,he,retract z.prop]

omit [FiniteDimensional ℂ V] in
theorem dual_trace (g : Q.isometryGroup) (x : Module.End ℂ V) :
    Isometry.dual g (tracePoint Q x) = tracePoint Q (g.val.symm.conj x) :=
  trace_action (Isometry.adjoint g).toLinearMap g.val (fun _ ↦ rfl) x

end BMSZ.AC.ClassicalOrbit

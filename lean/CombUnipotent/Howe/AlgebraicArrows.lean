import CombUnipotent.Howe.AlgebraicJoint
import CombUnipotent.Howe.PolynomialAction

/-!
# Harish-Chandra arrows and the quotient map on pure tensors
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

namespace HC
variable (M : HC s X) (N : HC s Y)

def arrows : Submodule ℂ (X →ₗ[ℂ] Y) where
  carrier := {f | Respects M N f}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro f g hf hg
    exact ⟨fun k x ↦ by simp only [LinearMap.add_apply,hf.compact,hg.compact,map_add],
      fun A x ↦ by simp only [LinearMap.add_apply,hf.lie,hg.lie,map_add]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨fun k x ↦ by simp only [LinearMap.smul_apply,hf.compact,map_smul],
      fun A x ↦ by simp only [LinearMap.smul_apply,hf.lie,map_smul]⟩

theorem arrow_laws (f : M.arrows N) : Respects M N f.val := f.prop

theorem arrow_onto {M : HC s X} {N : HC s Y} (hn : N.Irreducible)
    (f : M.arrows N) (hf : f ≠ 0) : Function.Surjective f.val := by
  apply LinearMap.range_eq_top.mp
  exact (hn.2 _ (M.arrow_laws N f).range).resolve_left fun h ↦
    hf (Subtype.ext (LinearMap.range_eq_bot.mp h))

end HC

namespace Model
variable (Z : Model s t α β b) (M : HC s X) {T : HC t (Z.Full M)}
  (hr : Z.Realizes M T) (N : HC t Y)

theorem q_source (g : G) (p : Pol ι) (x : X) :
    Z.q M (a g p) x = Z.q M p (M.K g⁻¹ x) := by
  have e := Z.compact_relation M g p (M.K g⁻¹ x)
  have e' : M.K g (M.K g⁻¹ x) = x := by
    change (M.K g * M.K g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rwa [e'] at e

include hr in
theorem q_target (h : H) (p : Pol ι) (x : X) :
    Z.q M (b.move h p) x = T.K h (Z.q M p x) := by
  rw [hr.1]
  rfl

include hr in
theorem q_targetLie (A : P.g) (p : Pol ι) (x : X) :
    Z.q M (Z.omegaLeft A p) x = T.D A (Z.q M p x) := by
  rw [hr.2]
  rfl

def joint_of_arrow (hr : Z.Realizes M T) : T.arrows N →ₗ[ℂ] Z.AlgebraicJoint M N where
  toFun f := ⟨(Z.q M).compr₂ f.val,by
    have h := T.arrow_laws N f
    constructor
    · intro g p x
      exact congrArg f.val (Z.q_source M g p x)
    · intro A p x
      exact (congrArg f.val (eq_neg_of_add_eq_zero_left (Z.lie_relation M A p x))).trans
        (map_neg f.val _)
    · intro k p x
      exact (congrArg f.val (Z.q_target M hr k p x)).trans (h.compact k _)
    intro A p x
    exact (congrArg f.val (Z.q_targetLie M hr A p x)).trans (h.lie A _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Model
end BMSZ.AC

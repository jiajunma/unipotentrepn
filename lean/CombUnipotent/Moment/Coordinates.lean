import CombUnipotent.Moment.Regular
import CombUnipotent.Moment.Stabilizers

/-! # Closed matrix equations for the full isometry group and its graded subgroup -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

/-- A complex affine algebraic group in a fixed linear realization. -/
structure AffineGroup {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (i : G → E) : Prop where
  faithful : Function.Injective i
  closed : @IsClosed E (Zariski.topology E) (Set.range i)
  mul : ∃ f : E × E → E, Regular f ∧ ∀ x y, f (i x,i y) = i (x*y)
  inv : ∃ f : E → E, Regular f ∧ ∀ x, f (i x) = i x⁻¹

/-- A homomorphism given by restrictions of polynomials in the chosen coordinates. -/
def AffineHom {G H E F : Type*} [Group G] [Group H]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (i : G → E) (j : H → F) (f : G →* H) :=
  ∃ p : E → F, Regular p ∧ ∀ x, p (i x) = j (f x)

namespace Mode

open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)
variable (m : Mode) [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem regular_moments : Regular (C.momentLeft D) ∧ Regular (C.momentRight D) :=
  ⟨Regular.compose (Regular.linear (C.bilAdjoint D)) (Regular.linear LinearMap.id),
    Regular.compose (Regular.linear LinearMap.id) (Regular.linear (C.bilAdjoint D))⟩

def equations (a : Module.End ℂ V) :=
  C.bilAdjoint C a ∘ₗ a = 1 ∧ (m.target C).S ∘ₗ a = a ∘ₗ (m.target C).S

theorem equations_iff (a : Module.End ℂ V) :
    m.equations C a ↔ ∃ b ∈ m.group C, b.toLinearMap = a := by
  constructor
  · rintro ⟨h,k⟩
    have hi : Function.Injective a :=
      Function.LeftInverse.injective (g := C.bilAdjoint C a) (fun x ↦ LinearMap.congr_fun h x)
    let b := LinearEquiv.ofInjectiveEndo a hi
    refine ⟨b,(m.member C b).mp ⟨?_,fun x ↦ LinearMap.congr_fun k x⟩,rfl⟩
    intro x y
    rw [form]
    exact (C.bilAdjoint_spec C a x (a y)).symm.trans
      (congrArg (C.B x) (LinearMap.congr_fun h y))
  · rintro ⟨b,hb,rfl⟩
    have he := (m.member C b).mpr hb
    refine ⟨LinearMap.ext fun y ↦ C.form_ext_right fun x ↦ ?_,LinearMap.ext he.grade⟩
    rw [comp_apply,C.bilAdjoint_spec]
    exact m.subgroup C hb x y

theorem inverse_linear {b : V ≃ₗ[ℂ] V} (hb : b ∈ m.group C) :
    C.bilAdjoint C b.toLinearMap = (b⁻¹).toLinearMap := by
  symm
  apply C.bilAdjoint_unique C
  intro x y
  simpa using m.subgroup C hb x (b.symm y)

theorem closed_equations {E : Type*} [AddCommGroup E] [Module ℂ E]
    {p : E → Module.End ℂ V} (hp : Regular p) :
    @IsClosed E (Zariski.topology E) {x | m.equations C (p x)} := by
  let : TopologicalSpace E := Zariski.topology E
  let s := Regular.const (E := E) (m.target C).S
  exact (Regular.equal (Regular.compose ((Regular.linear (C.bilAdjoint C)).comp hp) hp)
    (Regular.const 1)).inter ((s.compose hp).equal (hp.compose s))

end Mode

end BMSZ.Moment

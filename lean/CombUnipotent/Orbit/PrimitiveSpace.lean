import CombUnipotent.Orbit.GradingCartan
import CombUnipotent.Orbit.RealHeads
import CombUnipotent.Orbit.UnitaryMatch
import CombUnipotent.Orbit.StringSpace

/-! # The primitive multiplicity space as a classical space -/

noncomputable section

namespace BMSZ.Orbit.Jordan.RealHead
open Module LinearMap Hermitian ClassicalSpace
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V} {n : ℕ}
  {h : RealElement C T} (a : RealHead h n P)

def dot (_ : RealHead h n P) := C.d * (-1)^n

theorem dot_sq : a.dot * a.dot = 1 := by
  rw [dot,mul_mul_mul_comm,C.d_sq,StringSpace.signs,one_mul]

theorem dot_cases : a.dot = 1 ∨ a.dot = -1 := mul_self_eq_one_iff.mp a.dot_sq

/-- This sign is the one in the numerator of the primitive form
in the normalization of (9.1). -/
def pairing (_ : RealHead h n P) : LinearMap.BilinForm ℂ P :=
  (-1 : ℂ)^(n/2) • LinearMap.BilinForm.restrict (LinearMap.comp C.B (T^n)) P

theorem pairing_apply (x y : P) :
    a.pairing x y = (-1 : ℂ)^(n/2) * C.B ((T^n) x.val) y.val := rfl

theorem swap (x y : P) : a.pairing y x = C.ε * (-1)^n * a.pairing x y := by
  rw [pairing_apply,pairing_apply,skew_pow h.skew n y.val,C.B_swap ((T^n) x.val) y.val]
  ring

theorem real (x y : P) : a.pairing (a.stable.op x) (a.stable.op y) = conj (a.pairing x y) := by
  rw [pairing_apply,pairing_apply]
  change (-1 : ℂ)^(n/2) * C.B ((T^n) (C.J x.val)) (C.J y.val) = _
  rw [h.J_pow,C.B_J,map_mul,map_pow,map_neg,map_one]

theorem normalization (x y : P) :
    a.form.B x y = phase a.dot * a.pairing x (a.stable.op y) := by
  rw [pairing_apply]
  change primitiveFactor C.d n * C.B ((T^n) x.val) (C.J y.val) =
    phase a.dot * ((-1 : ℂ)^(n/2) * C.B ((T^n) x.val) (C.J y.val))
  rw [primitiveFactor,dot]
  ring

variable [FiniteDimensional ℂ V]

theorem polar : Nonempty (Grading a.form a.stable.op a.dot) := by
  let : NormedAddCommGroup P := (C.subInner P).toNormedAddCommGroup
  let : InnerProductSpace ℂ P := InnerProductSpace.ofCore (C.subInner P).toCore
  exact grading_exists a.nondegenerate a.dot_cases a.surjective
    (fun x y ↦ C.h_J y x) (fun x y ↦ h.form_J n x y)

def grading := Classical.choice a.polar

def space : ClassicalSpace P where
  ε := C.ε * (-1)^n
  d := a.dot
  ε_sq := by rw [mul_mul_mul_comm,C.ε_sq,StringSpace.signs,one_mul]
  d_sq := a.dot_sq
  B := a.pairing
  J := a.stable.op
  L := a.grading.L
  B_swap := a.swap
  J_sq x := by
    rw [dot,mul_mul_mul_comm,StringSpace.signs,mul_one]
    exact Subtype.ext (C.J_sq x)
  L_sq := a.grading.sq a.dot_cases
  B_J := a.real
  B_L := a.grading.isometry_B a.dot_cases a.surjective a.normalization
  comm := a.grading.commute a.dot_cases
  pos := a.grading.positive_B a.normalization

theorem signature : a.space.gradingSignature = h.pair n := by
  have he (δ : ℝ) : ((zero_real a.space).form 0).index δ ⊤ = (h.form n).index δ P := by
    refine Eq.trans ?_ (congrArg ((h.form n).index δ) P.range_subtype)
    apply Hermitian.pullback
    intro x
    rw [Hermitian.val,Hermitian.val,RealElement.form_apply,primitive_zero]
    exact congrArg Complex.re (a.normalization x x).symm
  rw [← (zero_real a.space).total_zero,← a.indices]
  exact Prod.ext (he 1) (he (-1))

end BMSZ.Orbit.Jordan.RealHead

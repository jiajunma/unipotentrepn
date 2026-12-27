import CombUnipotent.Analysis.IntegralCycleReflectionCover

/-! # The compact lift determined by the genuine real character -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic PolynomialImage
open scoped Classical

open Heisenberg OrbitFibre OrbitFibre.Polarized
variable {S A : Stage} (a b : Two.CompactLine S.native.defining)
  (d : Two.CompactLine A.native.defining)

abbrev G (S : Stage) := group S.space S.sig.kind

def value : S.native.K →* ℂ where
  toFun x := if S.sig.kind = .M then a.value x else 1
  map_one' := by change (if S.sig.kind = .M then a.value 1 else 1) = 1; simp [a.one]
  map_mul' x y := by
    split
    · exact a.mul x x.prop y y.prop
    exact (one_mul _).symm

theorem value_eq (x : S.native.K) : value a x = value b x := by
  by_cases hm : S.sig.kind = .M
  · have h : b.value x = a.value x ^ (1:ℤ) :=
      a.lift b (j := MonoidHom.id S.G) hm hm S.onto (fun _ _ he ↦ he)
        (fun _ he ↦ he) (fun _ he ↦ he) 1 (fun _ _ ↦ (zpow_one _).symm) (.inl rfl) x.prop
    simpa only [value,MonoidHom.coe_mk,OneHom.coe_mk,ite_eq_left hm,zpow_one] using h.symm
  simp [value,hm]

theorem real_delta (x : S.native.K) :
    Two.gradeDet S.native.defining x = delta S.space (realCompact S x) :=
  positive_det S.space (S.native.defining.data.rep x) x.prop

def lift : S.native.K →* G S :=
  (realLift S (value a)).codRestrict (group S.space S.sig.kind) fun x ↦ by
    apply (mem S.space S.sig.kind _ _).mpr
    change if S.sig.kind = .M then value a x ^ 2 = delta S.space (realCompact S x)
      else value a x = 1
    split
    next hm => simpa [value,hm,← real_delta] using a.square hm _ x.prop
    next hm => simp [value,hm]

theorem lift_eq : lift a = lift b := by
  apply MonoidHom.ext
  intro x
  exact ext _ _ rfl (value_eq a b x)

theorem lift_matrix (e : ℤ) (x : S.native.K) :
    (cover S.space S.sig.kind e).rep (lift a x) = (S.native.defining.data.rep x).val := rfl

theorem lift_covers (e : ℤ) : Covers (cover S.space S.sig.kind e) (lift a) :=
  native_covers (S := S) (lift_matrix a e)

theorem lift_dual_covers (e : ℤ) :
    Covers (dualCover (cover S.space S.sig.kind e)) (lift a) := lift_covers a e

theorem active_line (h : Two.unitaryGrade S.sig.kind) (x : S.native.K) :
    line S.space S.sig.kind (lift a x) = a.value x := by
  rw [line]
  split
  next hm => exact (ite_eq_left hm : (if S.sig.kind = .M then a.value x else 1) = _)
  next hm =>
    have ht : S.sig.kind = .C ∨ S.sig.kind = .Dstar := h.imp_right (fun e ↦ e.resolve_left hm)
    exact ((a.det ht _ x.prop).trans (real_delta x)).symm

theorem character (v : ℤ) (x : S.native.K) :
    (cover S.space S.sig.kind (Two.exponent S.sig.kind v)).vacuum (lift a x) =
      a.value x ^ Two.exponent S.sig.kind v := by
  rw [vacuum]
  by_cases hu : Two.unitaryGrade S.sig.kind
  · rw [active_line a hu]
  rw [Two.exponent_zero hu,zpow_zero,zpow_zero]

theorem inverse_character (v : ℤ) (x : S.native.K) :
    (cover S.space S.sig.kind (-Two.exponent S.sig.kind v)).vacuum (lift a x) =
      a.value x ^ (-Two.exponent S.sig.kind v) := by
  rw [vacuum]
  by_cases hu : Two.unitaryGrade S.sig.kind
  · rw [active_line a hu]
  rw [Two.exponent_zero hu,neg_zero,zpow_zero,zpow_zero]

abbrev sourceCover (S A : Stage) :=
  cover A.space A.sig.kind (Two.exponent A.sig.kind (Two.imbalance S.sig))

abbrev targetCover (S A : Stage) :=
  cover S.space S.sig.kind (-Two.exponent S.sig.kind (Two.imbalance A.sig))

variable {x : ℕ} {X : Smooth A} (T : InductionStep.Theta S X x)
  (h : Two.Normalized T.Ω a d)

theorem zeta_source (y : A.native.K) :
    Two.zeta a d 1 y = (sourceCover S A).vacuum (lift d y) := by
  rw [Two.zeta,a.one,one_zpow,one_mul]
  exact (character d _ y).symm

theorem zeta_target (z : S.native.K) :
    Two.zeta a d z 1 = (targetCover S A).vacuum (lift a z) := by
  rw [Two.zeta,d.one,one_zpow,mul_one]
  exact (inverse_character a _ z).symm

include h

theorem agreement :
    PolynomialActions.CompactAgreement T.Ω (sourceCover S A) (targetCover S A)
      S.native.defining.data.rep A.native.defining.data.rep
      A.native.K.subtype S.native.K.subtype (lift d) (lift a) := by
  refine ⟨fun _ ↦ rfl,fun _ ↦ rfl,fun y ↦ ?_,fun z ↦ ?_⟩
  · rw [← zeta_source a d]
    exact h 1 (Kernel.compact _).one_mem _ y.prop
  rw [← zeta_target a d]
  exact h _ z.prop 1 (Kernel.compact _).one_mem

theorem real_source : RealMatrix (sourceCover S A) (lift d) := by
  apply native_matrix (S := A) (fun _ ↦ rfl)
  have hv : Continuous fun y : A.native.K ↦ T.Ω.vacuum (1,y.val) :=
    (T.Ω.coeff_continuous _ _).comp (continuous_const.prodMk continuous_subtypeVal)
  exact hv.congr fun y ↦
    (h.value (Kernel.compact _).one_mem y.prop).trans (zeta_source a d y)

theorem real_target : RealMatrix (targetCover S A) (lift a) := by
  apply native_matrix (S := S) (fun _ ↦ rfl)
  have hv : Continuous fun z : S.native.K ↦ T.Ω.vacuum (z.val,1) :=
    (T.Ω.coeff_continuous _ _).comp (continuous_subtypeVal.prodMk continuous_const)
  exact hv.congr fun z ↦
    (h.value z.prop (Kernel.compact _).one_mem).trans (zeta_target a d z)

theorem real_dual : RealMatrix (dualCover (targetCover S A)) (lift a) := by
  apply native_matrix (S := S) (fun _ ↦ rfl)
  have hv := (real_target a d T h).vacuum.comp continuous_inv
  exact hv.congr fun z ↦ congrArg (targetCover S A).vacuum (map_inv (lift a) z)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot

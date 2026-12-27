import CombUnipotent.Analysis.IntegralMarkOrbitAlternating

/-! # A complex noncompact string model on all six types -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

variable {l : ℕ} (A : StringFamily C l)

def diag (D : ClassicalSpace V) (n : ℕ) : Module.End ℂ (Fin (n+1) → V) :=
  sumMap fun i ↦ ((-1:ℂ)^i.val) • D.S

omit [FiniteDimensional ℂ V]

theorem diag_eval (v : Fin (n+1) → V) (i : Fin (n+1)) :
    diag C n v i = ((-1:ℂ)^i.val) • C.S (v i) := rfl

theorem diag_sq (v : Fin (n+1) → V) : diag C n (diag C n v) = v := by
  ext i
  rw [diag_eval,diag_eval,map_smul,C.S_sq,smul_smul,signs,one_smul]

theorem diag_shift (v : Fin (n+1) → V) :
    diag C n (shift n v) = -shift n (diag C n v) := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [diag_eval]
  | cast i => simp [diag_eval,pow_succ]

theorem diag_pair (v w : Fin (n+1) → V) :
    pairing C n (diag C n v) (diag C n w) = C.d * (-1)^n * pairing C n v w := by
  rw [StringSpace.pairing_apply,StringSpace.pairing_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (-1:ℂ)^i.val * (-1)^i.rev.val = (-1)^n := by
    rw [← pow_add,Fin.val_rev,show i.val + (n+1-(i.val+1)) = n by omega]
  rw [diag_eval,diag_eval,map_smul C.B,LinearMap.smul_apply,map_smul,C.B_S,
    smul_eq_mul,smul_eq_mul,← mul_assoc ((-1:ℂ)^i.val),h]
  ring

def grading : Module.End ℂ A.module :=
  sumMap fun i ↦ diag (A.M i).space i.val

theorem grading_sq (v : A.module) : grading A (grading A v) = v :=
  funext fun _ ↦ diag_sq _

theorem grading_move (v : A.module) : grading A (A.X v) = -A.X (grading A v) :=
  funext fun _ ↦ diag_shift _

theorem grading_form (v w : A.module) : A.family.space.B (grading A v) (grading A w) =
    C.d * A.family.space.B v w := by
  rw [A.family.form,A.family.form,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change pairing (A.M i).space i.val (diag _ _ (v i)) (diag _ _ (w i)) =
    C.d * pairing (A.M i).space i.val (v i) (w i)
  rw [diag_pair,← A.d,mul_assoc C.d,signs,mul_one]

theorem grading_size : size (grading A) = sig (A.element.read l) := by
  rw [grading,size_sum,A.read,(signature_sum _).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag,size_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ size_sign _ _

end BMSZ.ClassicalSpace.PolarOrbit.Graded

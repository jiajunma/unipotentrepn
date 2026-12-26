import CombUnipotent.CountingProof.QuaternionicOrbits
import CombUnipotent.Orbit.ImaginaryOrbits

/-! # Counting Proposition 10.15 on the actual intersection with i times the real Lie algebra -/

noncomputable section

namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit ClassicalSpace Quaternionic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {s : Kind} {dp : DualPart}

theorem single_D (h : OrbitInput dp .D) (ht : T ∈ C.g) (hc : HasColumns T (bvCols dp .D)) :
    SingleOrbit C T (bvCols dp .D) := by
  by_cases hn : dp = []
  · subst dp; exact SingleOrbit.empty ht hc
  refine SingleOrbit.of_odd (fun he ↦ ?_) ht hc
  exact (bv_first_gt_second h (.inr (.inr rfl)) (fun _ ↦ hn)).ne (he 0).symm

/-- The equivalence includes the selection and the fixed signature.
No choice of a geometric representative enters the painting count. -/
def imaginary_paintings (h : OrbitInput dp (root s)) (hs : RowType C s 0)
    (hq : quaternionic s) (ht : T ∈ C.g) (hc : HasColumns T (bvCols dp (root s))) :
    FamilyAt dp s C.gradingSignature ≃ ImaginaryClasses C T := by
  cases s with
  | Cstar =>
    exact ((fixed_C h).orbits hs).trans
      (SingleOrbit.of_symplectic (C := C) hs.sign ht hc).imaginary
  | Dstar => exact ((fixed_D h).orbits hs).trans (single_D h ht hc).imaginary
  | _ => contradiction

theorem prop_10_15 (h : OrbitInput dp (root s)) (hs : RowType C s 0)
    (hq : quaternionic s) (ht : T ∈ C.g) (hc : HasColumns T (bvCols dp (root s))) :
    Finite (ImaginaryClasses C T) ∧
    Nat.card (FamilyAt dp s C.gradingSignature) = Nat.card (ImaginaryClasses C T) := by
  let e := imaginary_paintings h hs hq ht hc
  exact ⟨Finite.of_equiv _ e,Nat.card_congr e⟩

end BMSZ.Counting

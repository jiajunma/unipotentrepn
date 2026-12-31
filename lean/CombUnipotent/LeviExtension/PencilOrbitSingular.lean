import CombUnipotent.LeviExtension.PencilOrbitEquation
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Classical.Equivariance

/-! # Nilpotence descends from the conjugate lift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {X J : End ℂ V} (l : V ≃ₗ[ℂ] V)

/-- Nilpotence descends from the conjugate lift. -/
theorem pencil_orbit_singular (y : End ℂ (middle Q E)) (he : middleLift hE y = l.conj X) (hn : IsNilpotent X) : IsNilpotent y := by
  rcases hn with ⟨m, hm⟩
  let A : End ℂ V := l.conj X
  have hA_apply (u : V) : A (l u) = l (X u) := by
    change l (X (l.symm (l u))) = l (X u)
    rw [l.symm_apply_apply]
  have hC : ∀ (k : ℕ) (u : V), (A ^ k) (l u) = l ((X ^ k) u) := by
    intro k
    induction k with
    | zero =>
        intro u
        simp
    | succ k ih =>
        intro u
        simp only [pow_succ, Module.End.mul_apply]
        rw [hA_apply u, ih (X u)]
  have hAm : A ^ m = 0 := by
    apply LinearMap.ext
    intro v
    change (A ^ m) v = 0
    calc
      (A ^ m) v = (A ^ m) (l (l.symm v)) := by
        rw [l.apply_symm_apply]
      _ = l ((X ^ m) (l.symm v)) := hC m (l.symm v)
      _ = 0 := by
        rw [hm]
        simp
  have hP : ∀ (k : ℕ) (w : middle Q E),
      (A ^ k) (w : V) = ((y ^ k) w : V) := by
    intro k
    induction k with
    | zero =>
        intro w
        simp
    | succ k ih =>
        intro w
        have hA_eq : A = middleLift hE y := he.symm
        have hAw : A (w : V) = (y w : V) := by
          rw [hA_eq]
          exact middle_apply hE y w
        simp only [pow_succ, Module.End.mul_apply]
        rw [hAw, ih (y w)]
  refine ⟨m, ?_⟩
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  have h := hP m w
  rw [hAm] at h
  simpa using h.symm

end BMSZ.Theory.LeviExtension.Effective

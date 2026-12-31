import CombUnipotent.LeviExtension.PencilOrbitEquation
import CombUnipotent.LeviExtension.PencilOrbitWitness
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Classical.Equivariance

/-! # Conjugation transfers the two pencil equations to l.conj X -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {X J : End ℂ V} (l : V ≃ₗ[ℂ] V)

/-- Conjugation transfers the two pencil equations to l.conj X. -/
theorem pencil_orbit_closed (hl : l ∈ Q.complexK) (hx : X ∈ Q.p) (he : l.conj J = grading hE) (hj : J * X = 0) (hk : X * J = 0) :
    ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ middleLift hE y = l.conj X := by
  have hmul (A B : End ℂ V) : l.conj (A * B) = l.conj A * l.conj B :=
    pencil_orbit_equation (X := B) (J := A) l
  have hzero : l.conj (0 : End ℂ V) = 0 := by
    apply LinearMap.ext
    intro v
    change l (0 : V) = 0
    exact map_zero l
  have h₁ : grading hE * l.conj X = 0 := by
    rw [← he, ← hmul J X, hj, hzero]
  have h₂ : l.conj X * grading hE = 0 := by
    rw [← he, ← hmul X J, hk, hzero]
  exact pencil_orbit_witness hE (l.conj X) (Q.conj_mem_p hl hx) h₁ h₂

end BMSZ.Theory.LeviExtension.Effective

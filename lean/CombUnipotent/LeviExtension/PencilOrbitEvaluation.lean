import CombUnipotent.LeviExtension.PencilOrbitExtension
import CombUnipotent.LeviExtension.WittPunctured

/-! # Pencil-orbit conjugation evaluates the total expression -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {X J Y : End ℂ V} {G : Type} [Group G] (s : Cover G Q)

/-- Pencil-orbit conjugation evaluates the total expression. -/
theorem pencil_orbit_evaluation (i l : V ≃ₗ[ℂ] V) (hi : i ∈ Q.complexK) (hl : l ∈ Q.complexK) (y : End ℂ (middle Q E)) (z : ℂ) (hj : l.conj J = grading hE) (hm : middleLift hE y = l.conj X) (hy : i.conj (z • J + X) = Y) : ∃ g : G, Y = total hE s g z y := by
  obtain ⟨g, hg⟩ := pencil_orbit_extension s i l hi hl (z • J + X)
  refine ⟨g, ?_⟩
  have H : l.conj (z • J + X) = z • grading hE + middleLift hE y := by
    rw [map_add, map_smul, hj, ← hm]
  change Y = (s.rep g).conj (z • grading hE + middleLift hE y)
  calc
    Y = i.conj (z • J + X) := hy.symm
    _ = (s.rep g).conj (l.conj (z • J + X)) := hg.symm
    _ = (s.rep g).conj (z • grading hE + middleLift hE y) := by rw [H]

end BMSZ.Theory.LeviExtension.Effective

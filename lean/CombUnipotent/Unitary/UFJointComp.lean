import CombUnipotent.Unitary.UFJointCoord
import CombUnipotent.Unitary.UFJointModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K E F X Y W V : Type} [Group K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The paired action respects multiplication on the full group. -/
theorem paired_orbit_mul (R : K →* (E ≃ₗᵢ[ℝ] E)) (S : K →* (F ≃ₗᵢ[ℝ] F)) (g k : K) (z : WithLp 2 (E × F)) :
    pairedOrbitAction R S (g * k) z =
      pairedOrbitAction R S g (pairedOrbitAction R S k z) := by
  have hfst : (pairedOrbitAction R S k z).fst = R k z.fst := by
    change ((pairedOrbitAction R S k z).ofLp).1 = R k z.fst
    rw [paired_orbit_coordinates R S k z]
  have hsnd : (pairedOrbitAction R S k z).snd = S k z.snd := by
    change ((pairedOrbitAction R S k z).ofLp).2 = S k z.snd
    rw [paired_orbit_coordinates R S k z]
  apply WithLp.ofLp_injective 2
  calc
    (pairedOrbitAction R S (g * k) z).ofLp =
        (R (g * k) z.fst, S (g * k) z.snd) :=
      paired_orbit_coordinates R S (g * k) z
    _ = (R g (R k z.fst), S g (S k z.snd)) := by
      rw [map_mul R g k, map_mul S g k] <;> rfl
    _ = (R g (pairedOrbitAction R S k z).fst,
        S g (pairedOrbitAction R S k z).snd) := by
      rw [hfst, hsnd]
    _ = (pairedOrbitAction R S g (pairedOrbitAction R S k z)).ofLp :=
      (paired_orbit_coordinates R S g (pairedOrbitAction R S k z)).symm

end BMSZ.Theory.Paper.JAMS

import CombUnipotent.Analysis.HeisenbergPairing

/-! # From the symplectic action to all oscillator coefficient hypotheses -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real
open scoped InnerProductSpace

variable {l : ℕ}
open Implementer

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Type*} [TopologicalSpace K]
  {n m c z z' : ℕ} {t : G → Coord n} {r : G → Coord m}
  {A : Oscillator G l}

namespace Oscillator

/-- Cartan frames for the action on the finite-dimensional phase space.
Only the compact frame operators must vary continuously together with
the test vector. No continuous choice of a frame for each g is needed. -/
structure CartanFrames (K : Type*) [TopologicalSpace K] (A : Oscillator G l)
    (c z z' : ℕ) (t : G → Coord n) (r : G → Coord m) where
  rot : K → Implementer l
  continuous : Continuous fun p : Model l × K ↦ (rot p.2).op p.1
  unitary : ∀ k, (rot k).UnitaryFrame
  frames : ∀ g, Nonempty (Frame rot (A.atPoint g) c z z' (t g) (r g))

variable (D : CartanFrames K A c z z' t r)

def CartanFrames.chart (D : CartanFrames K A c z z' t r) :
    OscillatorChart K l A.coeff c (2*c*n+z : ℕ) (2*c*m+z' : ℕ) t r where
  op := realMap D.rot
  cont := D.continuous
  u := ContinuousLinearMap.id ℝ _
  v := bar
  model g u v := (D.frames g).some.model u (bar v)

def vacuum (A : Oscillator G l) (g : G) : ℂ :=
  A.coeff g (Vacuum.vector l) (Vacuum.vector l)

theorem vacuum_eq (A : Oscillator G l) (g : G) :
    A.vacuum g = pairing ((A.atPoint g).op (Vacuum.vector l)) (Vacuum.vector l) := by
  rw [vacuum,coeff,Implementer.coeff_apply,bar_vector]

include D in
theorem CartanFrames.value (g : G) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Vacuum.CartanValue c z z' (t g) (r g) ζ (A.vacuum g) := by
  rw [vacuum_eq]
  exact (D.frames g).some.vacuum D.unitary

/-- On a balanced pair the compact vacuum character is trivial.
The remaining Cartan data are properties of the two source groups. -/
structure Balanced (A : Oscillator G l) where
  U : Subgroup G
  L : U
  fixed : ∀ k : U, (A.atPoint k).op (Vacuum.vector l) = Vacuum.vector l
  radial : ∀ g, ∃ (k k' : U) (b : ℝ → G), g = (k:G) * b 1 * k' ∧ b 0 = 1 ∧
    (L:G) * b 1 * (L:G)⁻¹ = (b 1)⁻¹ ∧ Continuous b

def Balanced.spherical (S : A.Balanced) : Vacuum.Spherical A.vacuum where
  K := S.U
  L := S.L
  normalized := by rw [vacuum_eq,A.one,unit]
  adjoint g := by
    rw [vacuum_eq,vacuum_eq,← (A.atPoint g).iso,← A.mul,mul_inv_cancel,A.one,
      pairing_wave,pairing_wave,← starRingEnd_apply,inner_conj_symm]
  compact k k' g := by
    rw [vacuum_eq,A.mul,S.fixed,A.mul,← S.fixed k, (A.atPoint k).iso,S.fixed,vacuum_eq]
  cartan g := by
    obtain ⟨k,k',b,h,hb,hi,hc⟩ := S.radial g
    exact ⟨k,k',b,h,hb,hi,(A.coeff_continuous _ _).comp hc⟩

include D in
theorem CartanFrames.positive (S : A.Balanced) (g : G) :
    A.vacuum g = (Vacuum.coefficient c z z' (t g) (r g) : ℂ) :=
  by simpa only [one_mul] using (S.spherical.cartanValue D.value g).eval

end Oscillator
end BMSZ.Analysis.Heisenberg

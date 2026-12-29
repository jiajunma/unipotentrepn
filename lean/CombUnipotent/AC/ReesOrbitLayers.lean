import CombUnipotent.AC.ReesOrbitReading
import CombUnipotent.AC.LayerReading

/-! # The sum of all ordinary stabilizer representations on an open orbit
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
    {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
variable [IsNoetherian (Poly V) M] (d : Compatible s v) (hr : Rational s (compactOp d))

/-- A genuine polynomial representation on the ordinary point fibre of
an ideal layer, including both central characters. -/
def layerClass (n : ℕ) (i : (orbitRanks Q xs).points) : KGroup s xs :=
  have : Module.Finite (Poly V) (power M (output Q xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have := finite_fibre (Layer M (output Q xs) n) ((orbitRanks Q xs).matrix i)
  Stabilizer.ofAction (regular_fibre (d.layer (preserve d xs) n) (rational_layer hr _ _) i)

theorem orbit_layers (i : (orbitRanks Q xs).points) {m : ℕ}
    (hp : power M (output Q xs) m = ⊥) :
    atOrbit s i ((Mixed.classes s xs).value v) =
      ∑ n ∈ Finset.range m, layerClass d hr n i := by
  have hv : (Mixed.classes s xs).valid v := Mixed.domain_iff.mpr ⟨inferInstance,⟨_,hp⟩,d,hr⟩
  rw [Mixed.layers d hv hp,map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have : Module.Finite (Poly V) (power M (output Q xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have := finite_fibre (Layer M (output Q xs) n) ((orbitRanks Q xs).matrix i)
  rw [orbit_reduced]
  exact Stabilizer.read_action (regular_fibre (d.layer (preserve d xs) n)
    (rational_layer hr _ _) i)

end BMSZ.AC.Rees

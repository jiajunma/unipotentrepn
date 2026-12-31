import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionPoint

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS Orbit.Levi
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] {v : G → M →+ M}
  {x y : Module.End ℂ V}

/-- A zero fibre of a finite module produces one annihilator nonzero at the point. -/
theorem annihilator_of_zero_fibre [Module.Finite (Poly V) M]
    (hz : Subsingleton (Fibre M x)) :
    ∃ p ∈ Module.annihilator (Poly V) M, ev x p = 1 := by
  obtain ⟨p, hpI, hp⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (point x).asIdeal (⊤ : Submodule (Poly V) M) Module.Finite.fg_top
      (point_spans_of_subsingleton hz)
  refine ⟨p, Module.mem_annihilator.mpr (fun z => hp z (by simp)), ?_⟩
  have hmem : p - 1 ∈ RingHom.ker (ev x) := hpI
  have h0 : ev x (p - 1) = 0 := RingHom.mem_ker.mp hmem
  rw [map_sub, map_one] at h0
  exact sub_eq_zero.mp h0

end BMSZ.AC.Bundles

import CombUnipotent.AC.ReesWeakShape
import CombUnipotent.AC.ReesWeakComparison

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres
open Analysis.SectionTen.HarishChandra
open OrbitFibre
open scoped TensorProduct

open Homogeneous hiding Poly

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {s : Cover G Q} {A M : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup M] [Module A M] {τ : Plane →ₐ[ℂ] A} {v : G →* Aˣ}
    {D : Q.g →ₗ[ℂ] A} {hK : ClassicalCover s}
    {X : Type} [AddCommGroup X] [Module ℂ X] {N : HC s X}

set_option maxHeartbeats 3200000 in
/-- The original comparison already determines the weak reading on
each containing shape using its original operators and reductions. -/
theorem weak_of_cycleComparison (h : cycleComparison (M := M) s τ v D hK N) :
    weakComparison (M := M) s τ v D hK N := by
  rcases h with ⟨S, hRS, hAS, hMS, i, hi, hSa, hSb, π, F, r, hπ, hπτ, hFD, hrv,
    ι, hι1, hι2, hι3, hx, hy, hW, hY, hpoints, hclass1, hclass2, hsymbol,
    hsupport, hpunctured, hNE, hshape⟩
  letI : Ring S := hRS
  letI : Algebra ℂ S := hAS
  letI : Module S M := hMS
  refine ⟨S, hRS, hAS, hMS, i, hi, hSa, hSb, π, F, r, hπ, hπτ, hFD, hrv,
    ι, hι1, hι2, hι3, hx, hy, hW, hY, hpoints, hclass1, hclass2, hsymbol,
    hsupport, hpunctured, hNE, ?_⟩
  intro xs hxs
  rcases hshape xs hxs with ⟨z, z', hr1, hr2, hr3, hr4, hT⟩
  refine ⟨z, z', hr1, hr2, hr3, hr4, ?_, hT⟩
  refine weak_on_shape hr1 hr2 hr3 ?_
  intro T
  exact ⟨(hT T).2.1, (hT T).2.2.2.1⟩

end BMSZ.AC.Rees

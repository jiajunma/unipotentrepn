import CombUnipotent.AC.ReesSliceScalars
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.OrbitPointSet

/-! # Agreement of point support with support of polynomial symbols
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

open Orbit
variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    {R : Type} [Ring R] [Algebra ℂ R] (ι : Affine.RingOf Q →ₐ[ℂ] R)
    (X : ModuleCat.{0} R)

def symbolSupport : Set (Module.End ℂ V) :=
  letI := Module.compHom X (ambient ι)
  Symbols.support Q X

theorem eval_mem_points (hf : finiteOver ι X) (x : Q.p) :
    Affine.evaluate x ∈ points ι X ↔ x.val ∈ symbolSupport ι X := by
  letI := Module.compHom X ι.toRingHom
  letI := Module.compHom X (ambient ι)
  letI : IsScalarTower (Poly V) (Affine.RingOf Q) X := slice_tower ι X
  haveI : Module.Finite (Affine.RingOf Q) X := hf
  change _ ↔ x.val ∈ Symbols.support Q X
  rw [Symbols.mem_slice_support,Module.mem_support_iff_of_finite,mem_points ι hf]
  rfl

variable {Y : ModuleCat.{0} R}

theorem symbolSupport_mono (hf : finiteOver ι X) (hg : finiteOver ι Y)
    (h : points ι X ⊆ points ι Y) :
    symbolSupport ι X ⊆ symbolSupport ι Y := by
  intro x hx
  exact (eval_mem_points ι Y hg ⟨x,hx.1⟩).mp
    (h ((eval_mem_points ι X hf ⟨x,hx.1⟩).mpr hx))

end BMSZ.AC.Rees

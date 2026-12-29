import CombUnipotent.AC.ReesSpecialPoints
import CombUnipotent.AC.ReesPuncturedSupport

/-! # The exact closed limit of a finite equivariant lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

variable {k B A : Type} [Field k] [CommRing B] [Algebra k B] [Ring A] [Algebra k A]
    (ι : B →ₐ[k] A) (X : ModuleCat.{0} A) (t : B) (f : End A X)

/-- Equality, including lower-dimensional components. The ideal on the
right cuts out the Zariski closure of the punctured support, with
the parameter equation imposed after taking the closure. -/
theorem closed_limit [IsAlgClosed k] [Algebra.FiniteType k B]
    (h : ∀ z : X, f z = ι t • z) (hi : Function.Injective f)
    (hf : finiteOver ι X) :
    points ι (ModuleCat.of A (X ⧸ f.range)) =
      {x | equations {y ∈ points ι X | y t ≠ 0} ≤ RingHom.ker x.toRingHom ∧ x t = 0} := by
  have ht : Function.Injective (fun z : X ↦ ι t • z) := by
    intro x y e
    exact hi ((h x).trans (e.trans (h y).symm))
  ext x
  exact (special_points ι X t f h hf x).trans
    (and_congr_left fun _ ↦ punctured_dense ι X t ht hf x)

end BMSZ.AC.Rees

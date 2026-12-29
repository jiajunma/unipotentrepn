import CombUnipotent.AC.OrbitPointSet
import CombUnipotent.AC.OrbitNullstellensatz

/-! # The equations of a pointwise support bound vanish up to powers
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

variable {X Y : ModuleCat.{0} R} {Z : Set (B →ₐ[k] k)}

theorem radical_bound [IsAlgClosed k] [Algebra.FiniteType k B] (h : onSet ι Z X) :
    equations Z ≤ (coordinateIdeal ι X).radical := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  rw [Ideal.radical_eq_jacobson]
  apply le_sInf
  rintro J ⟨hj,hm⟩
  obtain ⟨x,rfl⟩ := point_of_maximal (k := k) J hm
  have hx := (onSet_iff ι).mp h |>.2 ((mem_points ι h.1 x).mpr hj)
  exact fun a ha ↦ (mem_equations Z a).mp ha x hx

end BMSZ.AC.Orbit

import CombUnipotent.Annihilator.Integral

/-! # Differences after subtracting an invariant vector
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

theorem orbit_sub_scale {D : LieData} {B : Flag D} (R : B.Roots)
    {z t : B.Weight} (m : ℕ) (u v : R.weyl)
    (hg : u⁻¹ * v ∈ R.integralGroup z) (ht : ∀ g : R.integralGroup z, g.val.val t = t) :
  u.val (m • z - t) - v.val (m • z - t) = m • (u.val z - v.val z) := by
  have hst : u.val.symm (v.val t) = t := ht ⟨u⁻¹ * v, hg⟩
  have htuv : v.val t = u.val t := by
    have h := congrArg (fun w ↦ u.val w) hst
    simpa using h
  rw [map_sub, map_sub, map_nsmul, map_nsmul, htuv,
    sub_sub_sub_cancel_right, smul_sub]

end BMSZ.Counting.Continuation.AV.Flag.Roots

import CombUnipotent.Annihilator.TopAscent
import CombUnipotent.Annihilator.TopFinite
import CombUnipotent.Annihilator.TopBound

/-! # The regular dominant column from the central orbit criterion
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

/-- The test weight is independently integral. Its difference from the
regular dominant parameter need not be integral. -/
theorem Flag.Roots.maximum_integral_test (R : B.Roots) [Fintype R.weyl]
    {η x : B.Weight} (hr : R.RegularWeight η) (hd : R.DominantWeight η)
    (hx : x ∈ R.weightGroup) (hs : R.RegularWeight x) (ht : R.DominantWeight x) :
    ∀ w : R.integralGroup η, R.pairing (w.val.val η) x ≤ R.pairing η x :=
  Flag.Roots.bound_of_ascent (fun w : R.integralGroup η ↦ R.pairing (w.val.val η) x)
    (R.strict_integral_ascent hr hd hx hs ht)

theorem Standards.top_column_of_centre (Z : Standards R Y) (h : CentreTheorem R) :
    Z.TopColumn := by
  letI := R.finite_weyl
  letI := Fintype.ofFinite R.weyl
  apply Z.top_column_of_bound h.system h.2
  intro η hr hd x hx hs ht
  exact R.maximum_integral_test hr hd (R.lattice_integer hx) hs ht

end BMSZ.Counting.Continuation.AV

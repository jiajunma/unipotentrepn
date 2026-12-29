import CombUnipotent.Annihilator.TopMaximum
import CombUnipotent.Annihilator.ProjectiveInput

/-! # Reducing the regular Verma column to an orbit inequality
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

/-- It suffices to bound the integral orbit against regular dominant
directions in the root lattice, even for a nonintegral parameter. -/
theorem top_column_of_bound [Fintype R.weyl] (c : Central R) (ho : CentreOrbits R)
    (hb : ∀ η, R.RegularWeight η → R.DominantWeight η →
      ∀ x ∈ R.rootLattice, R.RegularWeight x → R.DominantWeight x →
      ∀ w : R.integralGroup η, R.pairing (w.val.val η) x ≤ R.pairing η x) :
    Z.TopColumn := by
  obtain ⟨x, hx, hr, hd⟩ := R.root_geometry.dominant 0
  rw [zero_add] at hr hd
  intro η hη dη
  exact Z.top_at_maximum c ho (R.pairing_dom (R.lattice_integer hx) hr hd)
    (hb η hη dη x hx hr hd)

end BMSZ.Counting.Continuation.AV.Standards

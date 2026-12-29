import CombUnipotent.Annihilator.InnerReflection
import CombUnipotent.Annihilator.EnvelopingEquiv
import CombUnipotent.Annihilator.Twist

/-! # Simple root denominators and their twists

The denominator uses the opposite root vector from the reflection triple.
The automorphism of the enveloping algebra is induced by the same inner map.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV

variable {D : LieData} {B : Flag D}

theorem Flag.Roots.rootLift_nonempty (R : B.Roots) (a : R.simples) : Nonempty (RootLift a) := by
  obtain ⟨f, k, w, hf, hn, hi, hr⟩ := R.inner_reflection a.val
  obtain ⟨t, ht⟩ := D.enveloping_equiv w
  exact ⟨⟨f, hf, k, hn, w.toLinearEquiv.toLinearMap, hi, hr, t, ht⟩⟩

end BMSZ.Counting.Continuation.AV

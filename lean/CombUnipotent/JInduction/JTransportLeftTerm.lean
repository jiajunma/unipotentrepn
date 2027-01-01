import CombUnipotent.JInduction.JTransportAtSource
import CombUnipotent.JInduction.JTransportPair
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The action on a transported summand. -/
theorem blockTransport_left_term (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (a : A.IntertwiningMap (S.comp φ)) (x : G × H) (B : C → Module.End ℂ U) (c : C) (v : U) : S (e (blockDest e x.1 c,1)) (a (blockTransport e A x B (blockDest e x.1 c) v)) = S x.1 (S (e (c,1)) (a (B c (A x.2⁻¹ v)))) := by
  rw [blockTransport_source φ e he A x B c v]
  have hi := IntertwiningMap.isIntertwining A (S.comp φ) a
    (blockEntry e x.1 c) (B c (A x.2⁻¹ v))
  change a (A (blockEntry e x.1 c) (B c (A x.2⁻¹ v))) =
    S (φ (blockEntry e x.1 c)) (a (B c (A x.2⁻¹ v))) at hi
  rw [hi]
  have hmul (g k : G) (z : Z) : S (g * k) z = S g (S k z) := by
    have h := congrArg (fun f : Module.End ℂ Z => f z) (map_mul S g k)
    change S (g * k) z = S g (S k z) at h
    exact h
  have hc : e (blockDest e x.1 c, 1) * φ (blockEntry e x.1 c) =
      x.1 * e (c, 1) := by
    calc
      e (blockDest e x.1 c, 1) * φ (blockEntry e x.1 c) =
          e (blockDest e x.1 c, blockEntry e x.1 c) := (he _ _).symm
      _ = x.1 * e (c, 1) := (block_coordinate e x.1 c).symm
  calc
    S (e (blockDest e x.1 c, 1))
        (S (φ (blockEntry e x.1 c)) (a (B c (A x.2⁻¹ v)))) =
      S (e (blockDest e x.1 c, 1) * φ (blockEntry e x.1 c))
        (a (B c (A x.2⁻¹ v))) := (hmul _ _ _).symm
    _ = S (x.1 * e (c, 1)) (a (B c (A x.2⁻¹ v))) := by rw [hc]
    _ = S x.1 (S (e (c, 1)) (a (B c (A x.2⁻¹ v)))) := hmul _ _ _

end BMSZ.Counting.JInduction

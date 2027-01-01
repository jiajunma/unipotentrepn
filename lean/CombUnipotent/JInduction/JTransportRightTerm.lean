import CombUnipotent.JInduction.JTransportAtSource
import CombUnipotent.JInduction.JTransportInverseFactor
import CombUnipotent.JInduction.JBlockRestrict
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- The action on each translated restriction. -/
theorem blockTransport_right_term (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (q : Representation.IntertwiningMap (S.comp φ) A) (z : ℂ) (x : G × H) (T : U →ₗ[ℂ] Z) (c : C) (v : U) : blockRestrict S (fun i => e (i,1)) q.toLinearMap z (biOperators S A x T) (blockDest e x.1 c) v = blockTransport e A x (blockRestrict S (fun i => e (i,1)) q.toLinearMap z T) (blockDest e x.1 c) v := by
  have hmul (g₁ g₂ : G) (w : Z) : S g₁ (S g₂ w) = S (g₁ * g₂) w := by
    rw [map_mul] <;> rfl
  have hint (h : H) (u : Z) : q.toLinearMap (S (φ h) u) = A h (q.toLinearMap u) :=
    IntertwiningMap.isIntertwining (S.comp φ) A q h u
  rw [blockTransport_source φ e he]
  simp only [blockRestrict_apply, biOperators_apply]
  rw [map_smul]
  refine congrArg (fun u => z • u) ?_
  rw [← hint (blockEntry e x.1 c) (S ((e (c, 1))⁻¹) (T (A x.2⁻¹ v)))]
  refine congrArg (fun u => q.toLinearMap u) ?_
  rw [hmul ((e (blockDest e x.1 c, 1))⁻¹) x.1 (T (A x.2⁻¹ v)), block_inverse_factor φ e he x.1 c, ← hmul]

end BMSZ.Counting.JInduction

import CombUnipotent.JInduction.JTransportRightTerm
import CombUnipotent.JInduction.JTransportPerm
import CombUnipotent.JInduction.JTransportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Hecke
open scoped Classical

variable {H G C U Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]

/-- Restriction intertwines the two actions. -/
theorem blockTransport_restrict (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (S : Representation ℂ G Z) (A : Representation ℂ H U) (q : Representation.IntertwiningMap (S.comp φ) A) (z : ℂ) (x : G × H) (T : U →ₗ[ℂ] Z) : blockRestrict S (fun i => e (i,1)) q.toLinearMap z (biOperators S A x T) = blockTransport e A x (blockRestrict S (fun i => e (i,1)) q.toLinearMap z T) := by
  funext i
  obtain ⟨c, rfl⟩ := (block_dest_bijective φ e he x.1).2 i
  apply LinearMap.ext
  intro v
  exact blockTransport_right_term φ e he S A q z x T c v

end BMSZ.Counting.JInduction

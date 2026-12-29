import CombUnipotent.Analysis.NativeRallisFlagMove
import CombUnipotent.Analysis.NativeRallisFixedSequence

/-! # Transport of the six bare characters and the deck sign -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.Family Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

variable {R : ClassicalGroup}

open Analysis.OpenCell.Induction Cutoff Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U B V : ClassicalGroup} {s : Kind} {xs ys : DualPart} {q r : Orbit.Signs}
  {F : Family A U R s xs q} {G : Family B V R s ys r}
  {i : Cases s xs} {j : Cases s ys}
  {u : F.Coordinates i} {v : G.Coordinates j}

namespace Move
variable (m : Move u v)

def pull (ψ : v.frame.native.large →* ℂ) : u.frame.native.large →* ℂ :=
  ψ.comp m.change.toMonoidHom

theorem injective : Function.Injective m.pull := by
  intro φ ψ h
  apply MonoidHom.ext
  intro b
  obtain ⟨a,rfl⟩ := m.change.surjective b
  exact DFunLike.congr_fun h a

theorem root (a : u.frame.native.large) :
    u.frame.native.siegel.root u.frame.native.paper a =
      v.frame.native.siegel.root v.frame.native.paper (m.change a) :=
  congrArg (fun z : ℂ ↦ (Real.sqrt ‖z‖ : ℂ)) (m.determinant a)

set_option maxHeartbeats 900000 in
theorem natural {ψ : v.frame.native.large →* ℂ} (hψ : v.frame.native.Natural ψ) :
    u.frame.native.Natural (m.pull ψ) := by
  refine ⟨hψ.continuous.comp m.continuous,?_,?_⟩
  · cases s with
    | B | D | C | M => exact fun a ↦ hψ.power (m.change a)
    | Cstar =>
      rw [SiegelCharacter.quaternion_root _ rfl hψ]
      intro a
      change v.frame.native.siegel.root v.frame.native.paper (m.change a) ^ 2 = _
      rw [← m.root,u.frame.native.siegel.root_square _
        (u.frame.native.quaternionic (.inl rfl)),u.frame.native.siegel_block]
    | Dstar =>
      rw [SiegelCharacter.quaternion_inverse _ rfl hψ]
      intro a
      change reciprocal (v.frame.native.siegel.root v.frame.native.paper) (m.change a) ^ 2 = _
      rw [← u.frame.native.opposite_square (u.frame.native.quaternionic (.inr rfl)) a,
        reciprocal_apply,reciprocal_apply,m.root]
  · intro hs a ha hne
    apply hψ.genuine hs (m.change a)
    · change rep R (m.k.val * a.val * m.k.val⁻¹) = 1
      change rep R a.val = 1 at ha
      rw [map_mul,map_mul,ha,map_inv,mul_one,mul_inv_cancel]
    exact fun h ↦ hne (m.change.injective (h.trans (map_one m.change).symm))

end Move

end BMSZ.Theory.SiegelSeed

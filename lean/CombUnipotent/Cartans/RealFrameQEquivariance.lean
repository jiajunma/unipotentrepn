import CombUnipotent.Cartans.RealFrameQMove

/-! # The two-sided action on the actual signed charts -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ} {B G : Type}

open RealMatrix Standard
open CartanB.Langlands.Chamber (Plane)
variable {T K : Type} (a : T ≃ Fin t) (b : K ≃ Plane s r)

variable {L : Type} [Group L] (φ : L →* SignedPerm K)
open Roots

theorem toggle_eq :
    rename (Q.pad t b) (Q.toggle t K) = turn t s r := by
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    obtain ⟨j|j,rfl⟩ := (Q.pad t b).surjective i
  · rw [rename_perm]; rfl
  · rw [rename_perm]; rfl
  · rw [rename_sign]; rfl
  · rw [rename_sign]; rfl

theorem chart_real (g : H T × L) (v : SignedPerm (Axis T K)) :
    chart a b (realMap _ φ g * v) =
      Q.embed t b (realMap _ φ (move a g)) * chart a b v := by
  rw [chart_apply,chart_apply,map_mul,move_real]
  change turn t s r * _ = rename (Q.pad _ b) (MulAut.conj _ _) * _
  rw [MulAut.conj_apply,map_mul,map_inv,map_mul,toggle_eq]
  group

theorem returns_iff (e : B ⊕ G ≃ Axis T K) (v w : SignedPerm (Axis T K))
    (u : CartanSp.Cross B G) (g : H T × L) :
    chart a b w * block (e.trans (pad a b)) u =
        Q.embed t b (realMap _ φ (move a g)) * chart a b v ↔
      w * block e u = realMap _ φ g * v := by
  rw [← chart_real,← chart_block,(chart a b).injective.eq_iff]

end BMSZ.Counting.CartanQ.Langlands

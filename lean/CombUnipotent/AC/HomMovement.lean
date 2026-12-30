import CombUnipotent.AC.HomAlong
import CombUnipotent.AC.HomMix

/-! # The substitution matrices on the mixed creation space -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical

variable {κ ι η G : Type} [Fintype κ] [Fintype ι] [Fintype η]
  [DecidableEq κ] [DecidableEq ι] [DecidableEq η] [Monoid G]
  {e : κ × ι ≃ η} {σ : η → Bool} {s : ι → Bool}
  (h : Compatible e σ s)
  (A B : G →* Matrix ι ι ℂ)
  (ha : ∀ g, Respects s (A g)) (hb : ∀ g, Respects s (B g))

include h ha hb in
omit [DecidableEq η] in
theorem motion_mul (g k : G) :
    mix σ (along e (A (g * k))) (along e (B (g * k))) =
      mix σ (along e (A g)) (along e (B g)) *
      mix σ (along e (A k)) (along e (B k)) := by
  rw [map_mul,map_mul,along_mul,along_mul,
    mix_mul _ _ (along_blocks e h (ha k)) (along_blocks e h (hb k))]

def motion (h : Compatible e σ s)
    (A B : G →* Matrix ι ι ℂ)
    (ha : ∀ g, Respects s (A g)) (hb : ∀ g, Respects s (B g)) :
    G →* Matrix η η ℂ where
  toFun g := mix σ (along e (A g)) (along e (B g))
  map_one' := by rw [map_one,map_one,along_id,mix_id]
  map_mul' := motion_mul h A B ha hb

theorem along_dual {A B : Matrix ι ι ℂ} (e : κ × ι ≃ η)
    (hp : Aᵀ * B = 1) : (along e A)ᵀ * along e B = 1 := by
  rw [along_transpose,← along_mul,hp,along_id]

end BMSZ.AC.TypeA.HomCompact

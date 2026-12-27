import CombUnipotent.Cartans.RealFrameQPacket

/-! # Using a single source and a single full Weyl action across all shapes -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB (rename_blocks)
variable {T K B G J : Type}
  (e : B ⊕ G ≃ Axis T K) (j : J ≃ G) (σ : SignedPerm G)

def order := (Equiv.sumCongr (Equiv.refl _) j).trans e

def change := block e (1,σ)

def localAction (w : CartanSp.Cross B J) : CartanSp.Cross B G :=
  (w.1,σ * rename j w.2 * σ⁻¹)

theorem block_order (w : CartanSp.Cross B J) :
    block (order e j) w = block e (w.1,rename j w.2) := by
  change rename e (rename (Equiv.sumCongr (Equiv.refl _) j)
    (Roots.blocks (w.1,w.2))) = _
  rw [rename_blocks]
  have h : rename (Equiv.refl _) w.1 = w.1 := SignedPerm.ext (Equiv.ext fun _ ↦ rfl) rfl
  rw [h]
  rfl

theorem action_square (w : CartanSp.Cross B J) :
    change e σ * block (order e j) w = block e (localAction j σ w) * change e σ := by
  rw [change,block_order,← map_mul,← map_mul]
  congr 1
  apply Prod.ext <;> simp [localAction]

theorem order_colors (v : SignedPerm (Axis T K)) : colors (order e j) v = colors e v := by
  funext i
  obtain ⟨a,rfl⟩ := v.π.surjective i
  obtain ⟨b|g,rfl⟩ := e.surjective a <;> rw [colors_image,colors_image] <;>
    simp [coloring,order]

theorem change_colors (v : SignedPerm (Axis T K)) :
    colors (order e j) (v * change e σ) = colors e v := by
  rw [order_colors]
  exact ((relabel e v _).mpr ⟨(1,σ),rfl⟩).symm

end BMSZ.Counting.CartanQ.Langlands

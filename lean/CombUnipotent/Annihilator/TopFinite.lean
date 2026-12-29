import CombUnipotent.Annihilator.PairingStep

/-! # A finite maximum forced by strict ascent
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

theorem bound_of_ascent {G : Type} [One G] [Finite G] (f : G → ℝ) (h : ∀ w : G, w ≠ 1 → ∃ u, f w < f u) :
  ∀ w, f w ≤ f 1 := by
  letI := Fintype.ofFinite G
  obtain ⟨u, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset G) f ⟨1, Finset.mem_univ 1⟩
  have hu1 : u = 1 := by
    by_contra hne
    obtain ⟨v, hv⟩ := h u hne
    exact (not_lt_of_ge (hmax v (Finset.mem_univ v))) hv
  rw [hu1] at hmax
  exact fun w => hmax w (Finset.mem_univ w)

end BMSZ.Counting.Continuation.AV.Flag.Roots

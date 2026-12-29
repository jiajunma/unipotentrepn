import CombUnipotent.AC.OrbitCoordinateLocus
import Mathlib.Order.Preorder.Finite

/-! # Selecting an orbit with minimal ideal outside the target
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

theorem minimal_equations (S : Finset (Set (B →ₐ[k] k))) (T : Set (B →ₐ[k] k))
  (h : ∃ U ∈ S, ¬ U ⊆ T) :
  ∃ U ∈ S, ¬ U ⊆ T ∧ ∀ V ∈ S, ¬ V ⊆ T → equations V ≤ equations U → equations U ≤ equations V := by
  let s := S.filter fun U ↦ ¬ U ⊆ T
  obtain ⟨V,hV,hn⟩ := h
  have hs : s.Nonempty := ⟨V,Finset.mem_filter.mpr ⟨hV,hn⟩⟩
  obtain ⟨U,hU,hm⟩ := Finset.exists_minimalFor equations s hs
  obtain ⟨hu,ht⟩ := Finset.mem_filter.mp hU
  exact ⟨U,hu,ht,fun _ hv hvt ↦ hm (Finset.mem_filter.mpr ⟨hv,hvt⟩)⟩

end BMSZ.AC.Orbit

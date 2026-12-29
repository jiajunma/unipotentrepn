import CombUnipotent.AC.OrbitResidue
import CombUnipotent.AC.OrbitSeparateUnion
import CombUnipotent.AC.OrbitMoveEquations

/-! # Separating an orbit from the surviving pieces
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
    {Γ : Type} (ρ : Γ → B →ₐ[k] B)
variable {T U : Set (B →ₐ[k] k)} {S : Finset (Set (B →ₐ[k] k))}

theorem avoid_residue (ht : cutOut T) (hs : ∀ V ∈ S, homogeneous ρ V) (hu : U ∈ S)
    {x : B →ₐ[k] k} (hx : x ∈ U) (hn : x ∉ T) :
    ∃ b : B, x b ≠ 0 ∧ ∀ y ∈ adjoinPieces T (residue S U), y b = 0 := by
  have h : ∀ V ∈ insert T (residue S U), ¬ equations V ≤ RingHom.ker x.toRingHom := by
    intro V hv hi
    rcases Finset.mem_insert.mp hv with rfl | hw
    · exact hn (ht _ hi)
    obtain ⟨hV,hm⟩ := Finset.mem_filter.mp hw
    exact hm (move_equations ρ (hs _ hV).1 x ((hs _ hu).2 x hx) hi)
  obtain ⟨b,hb,hv⟩ := separate_union x _ h
  refine ⟨b,hb,?_⟩
  rintro y (hy | ⟨V,hV,hy⟩)
  · exact hv T (Finset.mem_insert_self _ _) y hy
  exact hv V (Finset.mem_insert_of_mem hV) y hy

end BMSZ.AC.Orbit

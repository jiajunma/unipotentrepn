import CombUnipotent.AC.OrbitMinimal
import CombUnipotent.AC.OrbitPieces

/-! # Removing all pieces having the chosen closure
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
    {Γ : Type} (ρ : Γ → B →ₐ[k] B)
variable {T U : Set (B →ₐ[k] k)} {S : Finset (Set (B →ₐ[k] k))}

/-- Keep only pieces whose ideals are not contained in the selected ideal. -/
def residue (S : Finset (Set (B →ₐ[k] k))) (U : Set (B →ₐ[k] k)) :=
  S.filter fun V ↦ ¬ equations V ≤ equations U

theorem residue_ssubset (h : U ∈ S) : residue S U ⊂ S :=
  ⟨Finset.filter_subset _ _, fun hi ↦ (Finset.mem_filter.mp (hi h)).2 le_rfl⟩

theorem residue_bound (hm : ∀ V ∈ S, ¬ V ⊆ T → equations V ≤ equations U → equations U ≤ equations V) :
    equations (U ∪ adjoinPieces T (residue S U)) ≤ equations (adjoinPieces T S) := by
  intro a ha
  have hu : a ∈ equations U := equations_anti Set.subset_union_left ha
  rw [mem_equations] at ha ⊢
  rintro y (hy | ⟨V,hV,hy⟩)
  · exact ha y (Or.inr (Or.inl hy))
  by_cases ht : V ⊆ T
  · exact ha y (Or.inr (Or.inl (ht hy)))
  by_cases hi : equations V ≤ equations U
  · exact (mem_equations V a).mp (hm V hV ht hi hu) y hy
  exact ha y (Or.inr (Or.inr ⟨V,Finset.mem_filter.mpr ⟨hV,hi⟩,hy⟩))

end BMSZ.AC.Orbit

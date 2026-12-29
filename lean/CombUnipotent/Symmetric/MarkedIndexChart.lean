import CombUnipotent.Symmetric.MarkedIndexGrid

/-! # A chart on the entire weight coset of the numbered flag -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ)

/-- The weights in the flag model, including the chosen half-integral origin. -/
abbrev WeightCoset := ↥((lattice B a).coset (halfWeight B a w))

def cosetChart : (Fin n → ℤ) ≃ WeightCoset B a w :=
  Equiv.ofBijective
    (fun ν ↦ ⟨halfWeight B a w + integralWeight B a ν, latticeEquiv B a ν, rfl⟩)
    ⟨fun _ _ h ↦ label_injective B a w (congrArg Subtype.val h), by
      intro z
      obtain ⟨ν, hν, _⟩ := unique_coset_label B a w z.val z.property
      exact ⟨ν, Subtype.ext hν⟩⟩

theorem cosetChart_val (ν : Fin n → ℤ) :
    (cosetChart B a w ν).val = halfWeight B a w + integralWeight B a ν := rfl

theorem cosetChart_functional (ν : Fin n → ℤ) :
    (cosetChart B a w ν).val =
      xiDual B a (abstractWeight (fun i ↦ (w i : ℂ) / 2 + (ν i : ℂ))) :=
  label_functional B a w ν

theorem cosetChart_symm (z : WeightCoset B a w) :
    halfWeight B a w + integralWeight B a ((cosetChart B a w).symm z) = z.val :=
  congrArg Subtype.val ((cosetChart B a w).apply_symm_apply z)

def cosetStep (z : WeightCoset B a w) (b : (lattice B a).Q) : WeightCoset B a w :=
  ⟨z.val + b.val, coset_add_mem B a w z.val z.property b⟩

theorem cosetChart_add (ν β : Fin n → ℤ) :
    cosetStep B a w (cosetChart B a w ν) (latticeEquiv B a β) =
      cosetChart B a w (ν + β) := by
  apply Subtype.ext
  change halfWeight B a w + integralWeight B a ν + integralWeight B a β =
    halfWeight B a w + integralWeight B a (ν + β)
  rw [map_add, add_assoc]

theorem cosetChart_step (z : WeightCoset B a w) (b : (lattice B a).Q) :
    (cosetChart B a w).symm (cosetStep B a w z b) =
      (cosetChart B a w).symm z + (latticeEquiv B a).symm b := by
  obtain ⟨ν, rfl⟩ := (cosetChart B a w).surjective z
  obtain ⟨β, rfl⟩ := (latticeEquiv B a).surjective b
  rw [cosetChart_add, Equiv.symm_apply_apply, Equiv.symm_apply_apply, AddEquiv.symm_apply_apply]

theorem cosetChart_origin (b ν : Fin n → ℤ) :
    (cosetChart B a (translateWeight w b) ν).val = (cosetChart B a w (b + ν)).val :=
  rebase_value B a w b ν

theorem cosetChart_move (g : parityGroup w) (ν : Fin n → ℤ) :
    (weylEquiv B a g.val).val (cosetChart B a w ν).val =
      (cosetChart B a w (affineShift w g.val + arrange g.val.symm ν)).val :=
  label_weyl B a w g ν

theorem cosetChart_order (g : S n) (ν : Fin n → ℤ) :
    (weylEquiv B a g⁻¹).val (cosetChart B a w ν).val =
      (cosetChart B (g * a) w ν).val := by
  rw [cosetChart_functional, cosetChart_functional, change_order]

end BMSZ.Counting.Symmetric.Marked.Cartan

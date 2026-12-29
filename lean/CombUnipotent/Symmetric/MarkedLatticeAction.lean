import CombUnipotent.Symmetric.MarkedIntegralWeyl

/-! # Lattice and coset actions, with the numbering convention of Counting (4.5) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Equiv BMSZ.Counting.Continuation.AV

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ)

/-- The translation caused by changing the chosen origin of the lattice coset. -/
def affineShift (g : S n) (i : Fin n) : ℤ := (w (g.symm i) - w i) / 2

theorem affineShift_spec (g : parityGroup w) (i : Fin n) :
    arrange g.val.symm w i - w i = 2 * affineShift w g.val i := by
  have h : w (g.val.symm i) % 2 = w i % 2 := (parityGroup w).inv_mem g.property i
  change w (g.val.symm i) - w i = 2 * ((w (g.val.symm i) - w i) / 2)
  omega

def stabilizerElement (g : parityGroup w) : (lattice B a).stabilizer (halfWeight B a w) :=
  ⟨weylEquiv B a g.val, (stabilizer_iff B a w g.val).mpr g.property⟩

theorem move_weight (g : parityGroup w) (β : Fin n → ℤ) :
    (lattice B a).move (halfWeight B a w) (stabilizerElement B a w g) (latticeEquiv B a β) =
      latticeEquiv B a (affineShift w g.val + arrange g.val.symm β) := by
  apply Subtype.ext
  change (weylEquiv B a g.val).val (halfWeight B a w + integralWeight B a β) - halfWeight B a w =
    integralWeight B a (affineShift w g.val + arrange g.val.symm β)
  rw [map_add, weyl_integralWeight, weyl_halfWeight, add_sub_right_comm, map_add,
    (halfWeight_sub B a _ _ _).mpr (affineShift_spec w g)]

theorem change_order (g : S n) (z : Fin n → ℂ) :
    (weylEquiv B a g⁻¹).val (xiDual B a (abstractWeight z)) =
      xiDual B (g * a) (abstractWeight z) := by
  rw [← numberedWeight_eq, ← numberedWeight_eq, weylEquiv_apply]
  rfl

variable {w} {p : ℕ}

def uniformEquiv (hw : Roots.Coset p w) : S n ≃* (roots B a).integralGroup (halfWeight B a w) :=
  (weylEquiv B a).trans ((Subgroup.topEquiv).symm.trans
    (MulEquiv.subgroupCongr (integral_top B a hw).symm))

theorem uniformEquiv_val (hw : Roots.Coset p w) (g : S n) :
    (uniformEquiv B a hw g).val = weylEquiv B a g := rfl

theorem uniform_move (hw : Roots.Coset p w) (g : S n) (β : Fin n → ℤ) :
    (lattice B a).move (halfWeight B a w)
      ((lattice B a).integralIn (halfWeight B a w) (uniformEquiv B a hw g)) (latticeEquiv B a β) =
        latticeEquiv B a (affineShift w g + arrange g.symm β) :=
  move_weight B a w ⟨g, by rw [parity_top w hw]; exact Subgroup.mem_top _⟩ β

theorem uniform_coset (hw : Roots.Coset p w) (ν : (flag B a).Weight) :
    ν ∈ (lattice B a).coset (halfWeight B a w) ↔
      ∃ v : Fin n → ℤ, Roots.Coset p v ∧ halfWeight B a v = ν := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨β, rfl⟩ := (latticeEquiv B a).surjective q
    refine ⟨translateWeight w β, ?_, halfWeight_translate B a w β⟩
    intro i
    change (w i + 2 * β i) % 2 = _
    have := hw i
    omega
  · rintro ⟨v, hv, rfl⟩
    exact (coset_iff B a v w).mpr fun i ↦ (hv i).trans (hw i).symm

end BMSZ.Counting.Symmetric.Marked.Cartan

import CombUnipotent.Cartans.RealMatrixPacketLines

/-! # Restricting a specified full continuation representation -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (ρ : Representation ℂ G V)

variable {U : Type} [AddCommGroup U] [Module ℂ U] (σ : Representation ℂ T.ambient U)

/-- The assertion of Theorem 4.5 for a given action of the full cross group. -/
def InducedDecomposition : Prop := Nonempty (σ.Equiv T.standardModule)

theorem induced_iff_character [FiniteDimensional ℂ U] :
    T.InducedDecomposition σ ↔
      ∀ w, σ.character w = ∑ c : T.C, (T.row c).line.induced.character w := by
  rw [InducedDecomposition, ← CrossAction.char_iff, funext_iff]
  exact forall_congr' fun w ↦ by
    erw [standardModule, Symmetric.char_sum]
    rfl

theorem restrict_decomposition (e : ρ.Equiv (σ.comp T.incl))
    (h : T.InducedDecomposition σ) : T.IntegralModule ρ := by
  obtain ⟨d⟩ := h
  let f : Representation.Equiv (σ.comp T.incl) (T.standardModule.comp T.incl) :=
    Representation.Equiv.mk d.toLinearEquiv fun g ↦ d.1.2 (T.incl g)
  exact ⟨e.trans f⟩

theorem basis_of_decomposition (e : ρ.Equiv (σ.comp T.incl))
    (h : T.InducedDecomposition σ) : T.MonomialBasis ρ :=
  T.basis_of_module ρ (T.restrict_decomposition ρ σ e h)

theorem standard_of_decomposition (e : ρ.Equiv (σ.comp T.incl))
    (h : T.InducedDecomposition σ) : T.Standard ρ :=
  T.standard_of_basis ρ (T.basis_of_decomposition ρ σ e h)

end BMSZ.Counting.Cartans.OrbitTable

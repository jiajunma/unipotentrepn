import CombUnipotent.Annihilator.TensorGenerators

/-! # Tensor objects and their labelled series -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {n : ℕ} {M N : Fibre D.U}

namespace Arrays
variable (e : Basis (Fin n) ℂ M.V) (N)

theorem diagonal_generated (h : Generated N) : Generated (tensor (diagonalAction e) N) := by
  obtain ⟨s,hs⟩ := h
  let S := (Finset.univ ×ˢ s).image fun p : Fin n × N.V ↦ (Pi.single p.1 p.2 : Fin n → N.V)
  let W := generatedSpan (tensor (diagonalAction e) N) S
  have hw : ∀ u : D.U, W ≤ W.comap ((tensor (diagonalAction e) N).d u) :=
    generatedSpan_stable (N := tensor (diagonalAction e) N) S
  have hle : (⊤ : Submodule ℂ N.V) ≤ fullCoordinates N W := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,x,hx,rfl⟩
    apply full_stable N W e hw u
    intro i
    exact generatedSpan_mem (N := tensor (diagonalAction e) N) S _ (Finset.mem_image.mpr
      ⟨(i,x),Finset.mem_product.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩)
  exact ⟨S,top_unique fun x _ ↦ coords_mem N W x fun _ ↦ hle Submodule.mem_top⟩

theorem diagonal_belongs (h : B.Rep N) : B.Rep (tensor (diagonalAction e) N) :=
  ⟨diagonal_generated N e h.1,diagonal_local N e h.2⟩

end Arrays

namespace Tensors

variable (T : Tensors Q) {I : Type} {Y : HighestLabels B I}

theorem products (h : FiniteHighest Y) : Nonempty (Products T Y.obj) := by
  let dim (f : T.F) := (T.valid f).choose
  let b (f : T.F) : Basis (Fin (dim f)) ℂ (T.obj f).V := (T.valid f).choose_spec.choose
  let a (f : T.F) := Arrays.diagonalAction (b f)
  let L (f : T.F) (i : I) := Arrays.tensor (a f) (Y.obj i)
  have hl (f : T.F) (i : I) : B.Rep (L f i) := Arrays.diagonal_belongs (Y.obj i) (b f) (Y.belongs i)
  choose F hF using fun f i ↦ h.1 _ (hl f i)
  exact ⟨⟨L,dim,b,a,fun f ↦ Arrays.diagonal_degree (b f),
    fun f i ↦ Arrays.realization _ _,F,hF⟩⟩

end Tensors
end BMSZ.Counting.Continuation.AV

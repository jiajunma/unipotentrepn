import CombUnipotent.Symmetric.MarkedDiagonal

/-! # From a diagonal membership test to the full subgroup on individual lines -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Frame
open Module

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {x : Marked n} {u : Bool} {B : Basis (Fin n) ℂ V} {G : Subgroup (V ≃ₗ[ℂ] V)}

def diagonalHom (h : ∀ z, diag B z ∈ G ↔ z ∈ x.torus u) :
    x.torus u →* lineGroup B G.subtype where
  toFun z := ⟨⟨diag B z.val, (h _).mpr z.property⟩, z.val, rfl⟩
  map_one' := Subtype.ext (Subtype.ext ((diag B).map_one))
  map_mul' z y := Subtype.ext (Subtype.ext ((diag B).map_mul z.val y.val))

theorem diagonal_bijective (h : ∀ z, diag B z ∈ G ↔ z ∈ x.torus u) :
    Function.Bijective (diagonalHom h) := by
  constructor
  · intro z y he
    exact Subtype.ext (diag_injective B (congrArg (fun g ↦ g.val.val) he))
  · intro g
    obtain ⟨z, hz⟩ := g.property
    change diag B z = g.val.val at hz
    have ht : z ∈ x.torus u := (h z).mp (hz.symm ▸ g.val.property)
    exact ⟨⟨z, ht⟩, Subtype.ext (Subtype.ext hz)⟩

def diagonalEquiv (h : ∀ z, diag B z ∈ G ↔ z ∈ x.torus u) :
    x.torus u ≃* lineGroup B G.subtype :=
  MulEquiv.ofBijective (diagonalHom h) (diagonal_bijective h)

theorem diagonalEquiv_apply (h : ∀ z, diag B z ∈ G ↔ z ∈ x.torus u) (z : x.torus u)
    (i : Fin n) : (diagonalEquiv h z).val.val (B i) = values z i • B i :=
  diag_apply B z.val i

end BMSZ.Counting.Symmetric.Marked.Frame

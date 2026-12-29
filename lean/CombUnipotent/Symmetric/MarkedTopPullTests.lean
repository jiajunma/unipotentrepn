import CombUnipotent.Symmetric.MarkedTopFamilyRead

/-! # Comparison of continuous lines and their scalar actions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Theory BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.FiniteIrrep

theorem transport_of_scalar {G H : Type} [Group G] [Group H] (e : G ≃* H) (X : Action G)
    (Y : Action H)
    (χ : G →* ℂ) (ψ : H →* ℂ)
    (hx : ∀ g v, X.act g v = χ g • v) (hy : ∀ k v, Y.act k v = ψ k • v)
    (f : X.V ≃L[ℂ] Y.V)
    (he : χ = ψ.comp e.toMonoidHom) :
    ∀ g v, f (X.act g v) = Y.act (e g) (f v) := by
  intro g v
  rw [hx, hy, map_smul, he]
  rfl

end BMSZ.Counting.Symmetric.Marked.Cartan

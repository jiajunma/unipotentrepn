import CombUnipotent.Symmetric.MarkedMonomialLie
import CombUnipotent.Symmetric.MarkedCoverSubgroup
import CombUnipotent.Symmetric.MarkedLinearFrame

/-! # Tensor factors on ordinary and lifted line centralizers -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Standard.UnitaryBlocks BMSZ.UnitaryFock Covariant Covariant.Signature
open BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {x : Marked n} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {B : Basis (Fin n) ℂ W} {G : Type*} [Group G] (ρ : G →* W ≃ₗ[ℂ] W)
  (a : S n) (β : Fin n → ℤ)

theorem tensorFactor_at {u : Bool} (g : lineGroup B ρ) (z : x.torus u)
    (h : ∀ i, ρ g.val (B i) = values z i • B i) :
    tensorFactor B ρ a β g = x.latticeChar u (arrange a β) z := by
  have he : lineValues B ρ g = z.val :=
    diag_injective B ((diag_lineValues B ρ g).trans (diag_of_basis_action B (ρ g.val) z.val h))
  rw [tensorFactor_apply, he]
  exact DFunLike.congr_fun (monomial_torus x u (arrange a β)) z

theorem linear_tensorFactor {q : Bool} {X : LinearData q W} (h : x.LinearFrame X B) :
    (tensorFactor B X.group.subtype a β).comp h.linearEquiv.toMonoidHom =
      x.latticeChar false (arrange a β) :=
  MonoidHom.ext fun z ↦ tensorFactor_at _ a β (h.linearEquiv z) z (h.linear_apply z)

theorem unitary_tensorFactor {X : UnitaryData W} (h : x.UnitaryFrame X B) :
    (tensorFactor B X.group.subtype a β).comp h.unitaryEquiv.toMonoidHom =
      x.latticeChar true (arrange a β) :=
  MonoidHom.ext fun z ↦ tensorFactor_at _ a β (h.unitaryEquiv z) z (h.unitary_apply z)

theorem plain_tensorFactor {g : GroupLabel} {C : Basis (Fin n) ℂ (V g)}
    (h : x.UnitaryFrame (signatureSpace g) C) (hg : g.1 = false) :
    (tensorFactor C (Sheet.linear g) a β).comp (h.plainEquiv hg).toMonoidHom =
      x.latticeChar true (arrange a β) :=
  MonoidHom.ext fun z ↦ tensorFactor_at (Sheet.linear g) a β (h.plainEquiv hg z) z
    (h.plain_apply hg z)

variable {s : BMSZ.Orbit.Signs} {C : Basis (Fin n) ℂ (V (true, s))}
  (h : x.UnitaryFrame (signatureSpace (true, s)) C)

theorem cover_tensorFactor :
    (tensorFactor C (Sheet.linear (true, s)) a β).comp h.coverEquiv.toMonoidHom =
      (x.latticeChar true (arrange a β)).comp (Det.project x) :=
  MonoidHom.ext fun z ↦ tensorFactor_at (Sheet.linear (true, s)) a β
    (h.coverEquiv z) (Det.project x z) (h.cover_apply z)

/-- Even on the genuine sheet, an integral tensor factor has trivial deck sign. -/
theorem cover_tensorFactor_deck :
    tensorFactor C (Sheet.linear (true, s)) a β (h.coverEquiv (Det.deck x)) = 1 := by
  have he := DFunLike.congr_fun (cover_tensorFactor a β h) (Det.deck x)
  exact he.trans (map_one (x.latticeChar true (arrange a β)))

end BMSZ.Counting.Symmetric.Marked.Cartan

import CombUnipotent.Symmetric.MarkedAxisEigen

/-! # The upper bound of Counting (6.9) from complex coordinate derivatives -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module _root_.BMSZ.Counting.Symmetric.Marked.Frame BMSZ.Counting.Continuation.AV BMSZ.Counting.Continuation.Wall

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n) (M : Fibre (endData V).U)

/-- Only first derivatives at the identity on the coordinate exponentials
are used. The action on the fibre is given on the entire torus. -/
def AxisDifferential (ρ : Representation ℂ (Fin n → ℂˣ) M.V) : Prop :=
  ∀ i v (L : Dual ℂ M.V), HasDerivAt (fun t : ℂ ↦ L (ρ (coordRay i t) v))
    (L (M.d ((endData V).gen (basisAxis B i).val) v)) 0

variable {Q : AddSubgroup (flag B a).Weight} {s : Multiset Q}

theorem diagonal_weights_integral (ρ : Representation ℂ (Fin n → ℂˣ) M.V)
    (hd : AxisDifferential B M ρ) (hs : Flag.Roots.WeightsOf (B := flag B a) Q M s)
    (ν : Q) (hn : ν ∈ s) : ν.val ∈ (lattice B a).Q := by
  obtain ⟨m, b, w, rfl, hw⟩ := hs
  obtain ⟨j, rfl⟩ := weight_index w ν hn
  apply lattice_of_axes B a
  intro i
  let D : End ℂ M.V := M.d ((endData V).gen (basisAxis B i).val)
  obtain ⟨v, hv, he⟩ := triangular_eigenvalue b D
    (fun k ↦ (w k).val (basisAxis B i)) (hw (basisAxis B i)) j
  exact periodic_eigenvalue ρ (coordRay i) (coordRay_add i)
    (coordRay_unit i Complex.exp_zero) (coordRay_period i) D (hd i) _ v hv he

/-- Restriction from the whole general linear group. There is no
diagonalizability hypothesis on the original multiset of weights. -/
theorem linear_weights_integral (ρ : Representation ℂ (V ≃ₗ[ℂ] V) M.V)
    (hd : ∀ i v (L : Dual ℂ M.V), HasDerivAt
      (fun t : ℂ ↦ L (ρ (diag B (coordRay i t)) v))
      (L (M.d ((endData V).gen (basisAxis B i).val) v)) 0)
    (hs : Flag.Roots.WeightsOf (B := flag B a) Q M s) (ν : Q) (hn : ν ∈ s) :
    ν.val ∈ (lattice B a).Q :=
  diagonal_weights_integral B a M (ρ.comp (diag B)) hd hs ν hn

theorem linear_weight_unique (ρ : Representation ℂ (V ≃ₗ[ℂ] V) M.V)
    (hd : AxisDifferential B M (ρ.comp (diag B)))
    (hs : Flag.Roots.WeightsOf (B := flag B a) Q M s) (ν : Q) (hn : ν ∈ s) :
    ∃! β : Fin n → ℤ, integralWeight B a β = ν.val := by
  obtain ⟨β, hβ⟩ := diagonal_weights_integral B a M _ hd hs ν hn
  exact ⟨β, hβ, fun _ h ↦ integralWeight_injective B a (h.trans hβ.symm)⟩

end BMSZ.Counting.Symmetric.Marked.Cartan

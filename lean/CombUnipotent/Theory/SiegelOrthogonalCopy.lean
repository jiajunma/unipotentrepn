import CombUnipotent.Theory.SiegelOrthogonalSimple

/-! # Recovering a constituent from a common polynomial -/

noncomputable section

namespace BMSZ.Theory.SiegelOrthogonal
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation
open SiegelLadder
open SiegelColumns SiegelMinor
open SiegelRegular

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}

variable {U : Submodule ℂ (H Q → ℂ)}

theorem polynomial [CompactSpace (H Q)] (v : Simple V) (hc : Regular V)
    (hf : f ∈ orbit V) : Expression f := by
  have he : orbit V ≤ (algebra Q).toSubmodule := by
    apply iSup_le
    intro k
    rintro _ ⟨g,hg,rfl⟩
    exact (of_left v hc hg).translate k
  exact he hf

theorem included (h : SiegelRegular.Full U) (d : Both V) (hf : f ∈ U) (hg : f ∈ V) (hn : f ≠ 0) :
    U ≤ V := by
  have hs : Both (U ⊓ V) :=
    ⟨fun k a ha ↦ ⟨h.stable.1 k a ha.1,d.1 k a ha.2⟩,
      fun k a ha ↦ ⟨h.stable.2 k a ha.1,d.2 k a ha.2⟩⟩
  have hz : U ⊓ V ≠ ⊥ :=
    (U ⊓ V : Submodule ℂ (H Q → ℂ)).ne_bot_iff.mpr ⟨f,⟨hf,hg⟩,hn⟩
  exact (h.simple _ inf_le_left hs hz).trans inf_le_right

theorem copies (u : Simple U) (v : Simple V) (hf : f ∈ U) (hg : f ∈ orbit V)
    (hn : f ≠ 0) : Nonempty (Copy U V) := by
  have hv := included v.full u.full.stable hg (SiegelRegular.within U hf) hn
  obtain ⟨z,hz,ne⟩ := V.ne_bot_iff.mp v.nonzero
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp
    (show z ∈ ⨆ k, U.map (SiegelRegular.right k) from hv (SiegelRegular.within V hz))
  exact u.copy v.stable s (fun d ↦ ne (Submodule.disjoint_def.mp d z hz hs))

end BMSZ.Theory.SiegelOrthogonal

import CombUnipotent.Theory.SiegelLadderScore

/-! # Finite spectra on a stable subspace -/

noncomputable section

namespace BMSZ.Theory.SiegelLadder
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}

/-- Spectrum inside the given stable space, without changing the carrier. -/
def spectrum (V : Submodule ℂ (H Q → ℂ)) (T : End ℂ (H Q → ℂ)) :=
  {c : ℂ | ∃ f ∈ V, f ≠ 0 ∧ T f = c • f}

theorem listed (T : End ℂ (H Q → ℂ)) (d : ∀ f ∈ V, T f ∈ V) (c : ℂ) :
    c ∈ spectrum V T ↔ Module.End.HasEigenvalue (T.restrict d) c := by
  rw [Module.End.hasEigenvalue_iff,Submodule.ne_bot_iff]
  constructor
  · rintro ⟨g,hg,hn,he⟩
    exact ⟨⟨g,hg⟩,Module.End.mem_eigenspace_iff.mpr (Subtype.ext he),
      fun hz ↦ hn (congrArg Subtype.val hz)⟩
  rintro ⟨v,hv,hn⟩
  exact ⟨v.val,v.prop,fun hz ↦ hn (Subtype.ext hz),
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)⟩

theorem finite [FiniteDimensional ℂ V] (T : End ℂ (H Q → ℂ))
    (d : ∀ f ∈ V, T f ∈ V) : (spectrum V T).Finite :=
  (Module.End.finite_hasEigenvalue (T.restrict d)).subset (fun c h ↦ (listed T d c).mp h)

theorem nonempty [FiniteDimensional ℂ V] (h : V ≠ ⊥) (T : End ℂ (H Q → ℂ))
    (d : ∀ f ∈ V, T f ∈ V) : (spectrum V T).Nonempty := by
  let _ : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr h
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (T.restrict d)
  exact ⟨c,(listed T d c).mpr hc⟩

theorem maximum [FiniteDimensional ℂ V] (h : V ≠ ⊥) (T : End ℂ (H Q → ℂ))
    (d : ∀ f ∈ V, T f ∈ V) :
    ∃ c ∈ spectrum V T, ∀ z ∈ spectrum V T, z.re ≤ c.re := by
  let S := finite T d
  obtain ⟨c,hc,hm⟩ := S.toFinset.exists_max_image Complex.re
    (S.toFinset_nonempty.mpr (nonempty h T d))
  exact ⟨c,S.mem_toFinset.mp hc,fun z hz ↦ hm z (S.mem_toFinset.mpr hz)⟩

end BMSZ.Theory.SiegelLadder

import CombUnipotent.Analysis.StarExactOpen
import CombUnipotent.Analysis.StarExactIntegral

/-!
# The quotient comparison for Construction Theorem 7.5

The outside inputs are the factorization, smoothing and open mapping
theorems used in Lemma 7.8 and the ordinary action on sections.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory

variable {E F U V : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Pairing E F} {B : Pairing U V} {i : E →ₗ[ℂ] U} {j : F →ₗ[ℂ] V}
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]

def Tests.inclusion (d : Tests A B i j) (hi : Continuous i) : Star A →L[ℂ] Star B :=
  ⟨d.carries.map,d.carries.continuous hi⟩

variable {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [OpensMeasurableSpace H] {μ : Measure H} [IsFiniteMeasureOnCompacts μ]
  {test : Set (H → ℂ)} {act : H → Star B → Star B} {dual : H → Star A.flip → Star A.flip}

/-- The map from the open-cell integral quotient is a topological
isomorphism. Invariance is checked before passing to the quotients. -/
theorem theorem_7_5 (d : Tests A B i j) (hi : Continuous i) (hj : Continuous j)
    (hc : Continuous fun z : U × V ↦ B z.1 z.2)
    (ht : ∀ f ∈ test, Continuous f ∧ HasCompactSupport f)
    (hdm : OpenCell.Factorization μ test act)
    (hs : OpenCell.Smoothing μ test dual (Pairing.reduce A))
    (ha : ∀ u, Continuous (fun h ↦ act h u))
    (L : H → U → U) (R : H → F → F)
    (hL : ∀ h u, act h (B.ker.mkQ u) = B.ker.mkQ (L h u))
    (hR : ∀ h y, dual h (A.flip.ker.mkQ y) = A.flip.ker.mkQ (R h y))
    (he : ∀ h u y, B (L h u) (j y) = B u (j (R h⁻¹ y)))
    (ho : Function.Surjective (d.inclusion hi) → IsOpenMap (d.inclusion hi)) :
    ∃ e : Star A ≃L[ℂ] Star B, ∀ x, e (A.ker.mkQ x) = B.ker.mkQ (i x) := by
  have hinv (h : H) (u : Star B) (y : Star A.flip) :
      d.mixed (act h u) y = d.mixed u (dual h⁻¹ y) := by
    obtain ⟨x,rfl⟩ := B.ker.mkQ_surjective u
    obtain ⟨z,rfl⟩ := A.flip.ker.mkQ_surjective y
    rw [hL,hR,d.mixed_mk,d.mixed_mk,he]
  obtain ⟨e,he'⟩ := OpenCell.smoothing_equiv (φ := d.inclusion hi) ht hdm hs ha
    (d.continuous_mixed hc hj) hinv d.mixed_agrees d.mixed_left d.injective ho
  exact ⟨e,fun x ↦ he' (A.ker.mkQ x)⟩

end BMSZ.Analysis.StarExact

import CombUnipotent.Theory.SiegelOrthogonalIntegral

/-! # Haar testing on a basis and nonzero orthogonal vectors -/

noncomputable section

namespace BMSZ.Theory.SiegelOrthogonal
open scoped Classical ComplexConjugate
open Module MeasureTheory SiegelRegular

variable {G : Type} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {U V W : Submodule ℂ (G → ℂ)} {f g h : G → ℂ}
  (μ : Measure G) [IsFiniteMeasure μ]

def Regular (V : Submodule ℂ (G → ℂ)) := ∀ f ∈ V, Continuous f

def test (h : Regular V) {ι : Type} (B : Basis ι ℂ U)
    (hu : U ≤ V) : V →ₗ[ℂ] (ι → ℂ) where
  toFun f i := pair μ (B i).val f.val
  map_add' f g := funext fun i ↦ add μ (h _ (hu (B i).prop)) (h _ f.prop) (h _ g.prop)
  map_smul' c f := funext fun i ↦ smul μ c (B i).val f.val

def functional (h : Regular V) (hu : U ≤ V) (f : V) : Dual ℂ U where
  toFun g := pair μ f.val g.val
  map_add' g z := add μ (h _ f.prop) (h _ (hu g.prop)) (h _ (hu z.prop))
  map_smul' c g := smul μ c f.val g.val

theorem annihilate (h : Regular V) {ι : Type} (B : Basis ι ℂ U)
    (hu : U ≤ V) (f : V) (he : test μ h B hu f = 0) :
    ∀ g ∈ U, pair μ g f.val = 0 := by
  have hz : functional μ h hu f = 0 := by
    apply B.ext
    intro i
    change pair μ f.val (B i).val = 0
    rw [swap]
    have hv : pair μ (B i).val f.val = 0 := congrFun he i
    rw [hv,map_zero]
  intro g hg
  rw [swap]
  change conj (functional μ h hu f ⟨g,hg⟩) = 0
  rw [hz,LinearMap.zero_apply,map_zero]

theorem witness (h : Regular V) [FiniteDimensional ℂ V] (hu : U < V) :
    ∃ f ∈ V, f ≠ 0 ∧ ∀ g ∈ U, pair μ g f = 0 := by
  let _ := Submodule.finiteDimensional_of_le hu.le
  let B := Module.finBasis ℂ U
  by_contra hn
  have hi : Function.Injective (test μ h B hu.le) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Subtype.ext
    by_contra he
    exact hn ⟨f.val,f.prop,he,annihilate μ h B hu.le f hf⟩
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Fintype.card_fin] at he
  exact (Submodule.finrank_lt_finrank_of_lt hu).not_ge he

end BMSZ.Theory.SiegelOrthogonal

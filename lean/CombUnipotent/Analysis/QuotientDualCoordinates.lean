import CombUnipotent.Analysis.QuotientDualOscillator

/-! # The Schrödinger coordinates of the direct sum -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.TensorIdentification
open MeasureTheory

variable {l m n : ℕ}

/-- Concatenation with an arbitrary relabeling of the coordinates. One can
use finSumFinEquiv when n is l+m. -/
def join (p : Fin l ⊕ Fin m ≃ Fin n) : Coord l × Coord m ≃ᵐ Coord n :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) p)

theorem volume_join (p : Fin l ⊕ Fin m ≃ Fin n) : MeasurePreserving (join p) :=
  (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) p).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ ℝ))

theorem product_norm (p : Fin l ⊕ Fin m ≃ Fin n) (x : Model l) (y : Model m) (f : Model n)
    (h : ∀ z, f (join p z) = x z.1 * y z.2) :
    ‖wave f‖ = ‖wave x‖ * ‖wave y‖ := by
  have he : pairing f f = pairing x x * pairing y y := by
    unfold pairing
    rw [← (volume_join p).integral_comp',← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [h,star_mul]
    ring
  simp only [pairing_wave,inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  apply RCLike.ofReal_injective (K := ℂ)
  rw [mul_pow,RCLike.ofReal_mul,RCLike.ofReal_pow,RCLike.ofReal_pow,RCLike.ofReal_pow]
  exact he

variable {G K H L : Type*}
  [Group G] [Group K] [Group H] [Group L] [TopologicalSpace G]
  [TopologicalSpace K] [TopologicalSpace H] [TopologicalSpace L]
  {e : Product l m ≃L[ℂ] Model n}
  {A : Oscillator (L × H) n} {B : Oscillator (H × G) l} {C : Oscillator (K × H) m}
  {j : G →* L} {ι : K →* L}

/-- A single pointwise action formula suffices. At the identity it gives the
product of Schwartz functions. Volume preservation then fixes normalization. -/
theorem splits_of_action (p : Fin l ⊕ Fin m ≃ Fin n)
    (h : ∀ g k a x y z, (A.atPoint (j g * ι k,a)).op (e (pureTensor x y)) (join p z) =
      (B.atPoint (a,g)).op x z.1 * (C.atPoint (k,a)).op y z.2) :
    Splits e A B C j ι := by
  have h₀ (x y z) : e (pureTensor x y) (join p z) = x z.1 * y z.2 := by
    have he := h 1 1 1 x y z
    rw [map_one,map_one,one_mul] at he
    change (A.atPoint 1).op (e (pureTensor x y)) (join p z) =
      (B.atPoint 1).op x z.1 * (C.atPoint 1).op y z.2 at he
    rw [A.one,B.one,C.one] at he
    exact he
  refine ⟨fun x y ↦ product_norm p x y _ (h₀ x y),?_⟩
  intro g k a x y
  apply SchwartzMap.ext
  intro z
  obtain ⟨z,rfl⟩ := (join p).surjective z
  rw [h,h₀]

end BMSZ.Analysis.Heisenberg.TensorIdentification

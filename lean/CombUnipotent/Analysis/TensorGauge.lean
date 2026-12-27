import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Seminorms for the projective tensor products in (6.8) and (7.8)

The projective seminorm is the largest seminorm bounded on simple tensors
by the product of the two specified seminorms. The same construction with
all representatives gives a quotient seminorm.
-/

noncomputable section
namespace BMSZ.Analysis
open scoped TensorProduct NNReal

variable {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- A family on which it suffices to check an additive estimate. -/
structure Generators (I E : Type*) [AddCommGroup E] [Module ℂ E] where
  vec : I → E
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  generate : ∀ P : E → Prop, P 0 → (∀ i, P (vec i)) →
    (∀ x y, P x → P y → P (x + y)) → ∀ x, P x

namespace Generators
variable {I : Type*} (S : Generators I E)

def Allowed := {p : Seminorm ℂ E // ∀ i, p (S.vec i) ≤ S.weight i}

private theorem bounded :
    BddAbove (Set.range fun p : S.Allowed ↦ p.val) := by
  rw [Seminorm.bddAbove_range_iff]
  apply S.generate
  · exact ⟨0, by rintro _ ⟨p, rfl⟩; exact (map_zero p.val).le⟩
  · intro i
    exact ⟨S.weight i, by rintro _ ⟨p, rfl⟩; exact p.property i⟩
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (map_add_le_add p.val x y).trans
      (add_le_add (ha ⟨p, rfl⟩) (hb ⟨p, rfl⟩))

def gauge : Seminorm ℂ E := ⨆ p : S.Allowed, p.val

theorem gauge_vec (i : I) : S.gauge (S.vec i) ≤ S.weight i := by
  let : Nonempty S.Allowed := ⟨⟨0, S.nonneg⟩⟩
  rw [gauge, Seminorm.iSup_apply S.bounded]
  exact ciSup_le fun p ↦ p.property i

theorem le_gauge (r : Seminorm ℂ E) (hr : ∀ i, r (S.vec i) ≤ S.weight i) :
    r ≤ S.gauge :=
  le_ciSup S.bounded (⟨r, hr⟩ : S.Allowed)

/-- The estimate survives arbitrary sums, even when its prefactor vanishes. -/
theorem bound (r : Seminorm ℂ E) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, r (S.vec i) ≤ C * S.weight i) (x : E) :
    r x ≤ C * S.gauge x := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst C
    simp only [zero_mul] at h ⊢
    exact S.generate (fun u ↦ r u ≤ 0) (map_zero r).le h
      (fun u v hu hv ↦ (map_add_le_add r _ _).trans (add_nonpos hu hv)) x
  let c : ℝ≥0 := ⟨C⁻¹, inv_nonneg.mpr hc⟩
  have hl (i : I) : (c • r) (S.vec i) ≤ S.weight i :=
    (inv_mul_le_iff₀ hpos).mpr (h i)
  exact (inv_mul_le_iff₀ hpos).mp (S.le_gauge _ hl x)

end Generators

/-- Generators and costs for the projective topology. -/
def tensorGenerators (p : Seminorm ℂ E) (q : Seminorm ℂ F) :
    Generators (E × F) (E ⊗[ℂ] F) where
  vec z := z.1 ⊗ₜ[ℂ] z.2
  weight z := p z.1 * q z.2
  nonneg _ := mul_nonneg (apply_nonneg p _) (apply_nonneg q _)
  generate _ _ ht ha x :=
    TensorProduct.inductionOn x (fun u v ↦ ht (u, v)) ha

def projective (p : Seminorm ℂ E) (q : Seminorm ℂ F) : Seminorm ℂ (E ⊗[ℂ] F) :=
  (tensorGenerators p q).gauge

theorem projective_tmul (p : Seminorm ℂ E) (q : Seminorm ℂ F) (x : E) (y : F) :
    projective p q (x ⊗ₜ[ℂ] y) ≤ p x * q y :=
  (tensorGenerators p q).gauge_vec (x, y)

/-- Extend a uniform bound in two variables from their chosen generators. -/
theorem Generators.bilinear {I K : Type*} (S : Generators I E) (T : Generators K F)
    (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, ‖B (S.vec i) (T.vec j)‖ ≤ C * S.weight i * T.weight j)
    (x : E) (y : F) :
    ‖B x y‖ ≤ C * S.gauge x * T.gauge y := by
  rw [mul_right_comm C]
  refine S.bound ((normSeminorm ℂ ℂ).comp (B.flip y)) (mul_nonneg hC (apply_nonneg _ _)) ?_ x
  intro i
  rw [mul_right_comm C]
  exact T.bound ((normSeminorm ℂ ℂ).comp (B (S.vec i)))
    (mul_nonneg hC (S.nonneg _)) (h i) y

end BMSZ.Analysis

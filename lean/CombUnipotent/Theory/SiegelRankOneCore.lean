import CombUnipotent.Theory.SiegelRankOneCircle

/-! # Harish-Chandra vectors in a continuous representation -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open QuotientDual StarExact.IntegralTests
variable {K G : Type} {ι : K → G} {χ : K → ℂ}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : G → Y →L[ℂ] Y}

/-- The rank-one Harish-Chandra module on the actual compact-finite vectors.
The two infinitesimal actions are limits of linear combinations of differences
of translates, as holds for derivatives in the complexified Lie algebra. -/
structure Core (ι : K → G) (χ : K → ℂ) (ρ : G → Y →L[ℂ] Y) where
  V : Submodule ℂ Y
  finite : ∀ v, v ∈ V ↔ FiniteOrbit ι ρ v
  dense : DenseRange (fun v : V ↦ v.val)
  alg : Algebra χ V
  compact : ∀ k v, (alg.act k v).val = ρ (ι k) v.val
  derived : ∀ b (v : V), (alg.step b v).val ∈ closure
    ((Submodule.span ℂ (Set.range fun g ↦ ρ g v.val - v.val)) : Set Y)

namespace Core
variable (D : Core ι χ ρ)

/-- The submodule part of the Harish-Chandra equivalence, only on this
one representation. -/
def Realizes : Prop :=
  ∀ S : Submodule ℂ D.V, (∀ k v, v ∈ S → D.alg.act k v ∈ S) →
    (∀ b v, v ∈ S → D.alg.step b v ∈ S) →
    ∃ T : Submodule ℂ Y, IsClosed (T : Set Y) ∧ (∀ g x, x ∈ T → ρ g x ∈ T) ∧
      S = T.comap D.V.subtype

theorem simple (hr : D.Realizes)
    (hi : Positive.Irreducible (fun g ↦ (ρ g).toLinearMap)) : D.alg.Simple := by
  intro S hk hd hn
  obtain ⟨T,ht,ha,rfl⟩ := hr S hk hd
  rcases hi T ht ha with h | h
  · rw [h] at hn
    exact (hn (by ext x; simp)).elim
  · rw [h,Submodule.comap_top]

theorem contains {v : Y} {a : K → ℂ} (hv : ∀ k, ρ (ι k) v = a k • v) : v ∈ D.V := by
  apply (D.finite v).mpr
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {v})
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  change ρ (ι k) v ∈ Submodule.span ℂ {v}
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

theorem weight (n : ℤ) (v : D.V) :
    D.alg.Weight n v ↔ ∀ k, ρ (ι k) v.val = χ k ^ n • v.val := by
  unfold Algebra.Weight
  refine forall_congr' (fun k ↦ ?_)
  rw [← D.compact,← Submodule.coe_smul_of_tower]
  exact Subtype.ext_iff

variable (L : Y →L[ℂ] ℂ)

def restrict : D.V →ₗ[ℂ] ℂ := L.toLinearMap.comp D.V.subtype

theorem annihilates (hi : ∀ g x, L (ρ g x) = L x)
    (b : Bool) (v : D.V) : D.restrict L (D.alg.step b v) = 0 := by
  refine show (D.alg.step b v).val ∈ L.ker from ?_
  apply closure_minimal _ L.isClosed_ker (D.derived b v)
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact LinearMap.mem_ker.mpr (by change L (_ - _) = 0; rw [map_sub,hi,sub_self])

theorem restrict_nonzero (ho : Function.Surjective L) : D.restrict L ≠ 0 := by
  intro he
  obtain ⟨v,hv⟩ := ho 1
  have h := D.dense.equalizer L.continuous (continuous_const (y := (0:ℂ)))
    (funext (fun x ↦ LinearMap.congr_fun he x))
  exact one_ne_zero (hv.symm.trans (congrFun h v))

end Core

end BMSZ.Theory.SiegelRankOne

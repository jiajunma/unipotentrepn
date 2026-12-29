import CombUnipotent.Analysis.NativeCompactPull
import CombUnipotent.Analysis.NativeOscillator
import CombUnipotent.Analysis.IntegralTenTensor
import CombUnipotent.Analysis.IntegralFockNativeMotion

/-! # The two compact operators on the original Fock embedding -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open BMSZ.Analysis.SectionTen.Moment Fock Fock.Schrodinger
open BMSZ.ClassicalSpace MvPolynomial Module Symplectic Heisenberg
attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup}

theorem compact_matrix (k : A.native.K) :
    (A.native.defining.data.rep k.val).val ∈ A.space.complexK := by
  have hk : (A.native.defining.data.rep k.val).val ∈ A.space.compactGroup := k.prop
  exact ⟨hk.1.1, hk.2⟩

theorem inverse_covers (g : A.V ≃ₗ[ℂ] A.V) (hg : g ∈ A.space.compactGroup) :
    ∃ k : A.native.K, (A.native.defining.data.rep k.val).val⁻¹ = g := by
  obtain ⟨x, hx⟩ := A.native.defining_surj ⟨g⁻¹, (A.space.compactGroup.inv_mem hg).1⟩
  have he : (A.native.defining.data.rep x).val = g⁻¹ := congrArg Subtype.val hx
  have hk : x ∈ A.native.K := by
    change (A.native.defining.data.rep x).val ∈ A.space.compactGroup
    rw [he]
    exact A.space.compactGroup.inv_mem hg
  exact ⟨⟨x, hk⟩, (congrArg Inv.inv he).trans (inv_inv g)⟩

namespace SchrödingerPair

variable (P : SchrödingerPair S A) {ι : Type} [Fintype ι]
  {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {R : Fock.Oscillator S.space A.space β} {φ : Pol ι →ₗ[ℂ] Model P.dim}
  (hi : LinearMap.ker β = ⊥) (ho : LinearMap.range β = S.space.polarization A.space)
  (hφi : Function.Injective φ) (h1 : φ 1 = Vacuum.vector P.dim)
  (hφ : ∀ w p, φ (R.op w p) = op P.model.basis w (φ p))

include hi ho hφi h1 hφ

theorem compact_source :
    ∃ (χ : A.native.K →* ℂ) (r : PolynomialMotion A.native.K ι), Continuous χ ∧
      (∀ k p, rightAction P.ω k.val (φ p) = χ k • φ (r.op k p)) ∧
      ∃ q : A.native.K → Module.End ℂ (ι → ℂ),
        (∀ k z p, eval z (r.op k p) = eval (q k z) p) ∧
        ∀ k z, β (q k z) = howeAction (1,(A.native.defining.data.rep k.val).val⁻¹) (β z) := by
  let π := (rightAction P.ω).comp A.native.K.subtype
  have hc (x) : Continuous fun k ↦ π k x :=
    (P.ω.strong x).comp (continuous_const.prodMk continuous_subtypeVal)
  choose q hq using fun k : A.native.K ↦ pull_exists hi ho S.space.complexK.one_mem (compact_matrix k)
  have := separating (X := Model P.dim)
  let c (k : A.native.K) := Two.zeta P.target.standard.line P.source.standard.line 1 k.val
  have he (k : A.native.K) (p) :
      π k (φ p) = c k • φ (aeval (variablePull (q k)) p) := by
    apply pull_action hi ho h1 hφ (g := S.native.defining.data.rep 1)
      (h := A.native.defining.data.rep k.val) (by rw [map_one]; exact S.space.complexK.one_mem)
      (compact_matrix k) _ _ (P.model.implements (1,k.val))
    · exact P.normalized 1 (Subgroup.one_mem _) k.val k.prop
    intro z
    rw [map_one]
    exact hq k z
  obtain ⟨χ, r, hχ, ht, hr⟩ := vacuum_motion π hc φ hφi q he
  exact ⟨χ, r, hχ, ht, q, hr, fun k z ↦ by simpa only [inv_one] using! hq k z⟩

theorem compact_target :
    ∃ (χ : S.native.K →* ℂ) (r : PolynomialMotion S.native.K ι), Continuous χ ∧
      (∀ k p, (Symplectic.target P.ω).act k.val (φ p) = χ k • φ (r.op k p)) ∧
      ∃ q : S.native.K → Module.End ℂ (ι → ℂ),
        (∀ k z p, eval z (r.op k p) = eval (q k z) p) ∧
        ∀ k z, β (q k z) = howeAction ((S.native.defining.data.rep k.val).val⁻¹,1) (β z) := by
  let π := (Symplectic.target P.ω).act.comp S.native.K.subtype
  have hc (x) : Continuous fun k ↦ π k x :=
    (P.ω.strong x).comp (continuous_subtypeVal.prodMk continuous_const)
  choose q hq using fun k : S.native.K ↦ pull_exists hi ho (compact_matrix k) A.space.complexK.one_mem
  have := separating (X := Model P.dim)
  let c (k : S.native.K) := Two.zeta P.target.standard.line P.source.standard.line k.val 1
  have he (k : S.native.K) (p) :
      π k (φ p) = c k • φ (aeval (variablePull (q k)) p) := by
    apply pull_action hi ho h1 hφ (g := S.native.defining.data.rep k.val)
      (h := A.native.defining.data.rep 1) (compact_matrix k)
      (by rw [map_one]; exact A.space.complexK.one_mem) _ _ (P.model.implements (k.val,1))
    · exact P.normalized k.val k.prop 1 (Subgroup.one_mem _)
    intro z
    rw [map_one]
    exact hq k z
  obtain ⟨χ, r, hχ, ht, hr⟩ := vacuum_motion π hc φ hφi q he
  exact ⟨χ, r, hχ, ht, q, hr, fun k z ↦ by simpa only [inv_one] using! hq k z⟩

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

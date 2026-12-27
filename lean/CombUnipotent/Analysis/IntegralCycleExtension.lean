import CombUnipotent.Analysis.IntegralFockExtend
import CombUnipotent.Analysis.IntegralPolarGeometryBound
import CombUnipotent.Analysis.IntegralCycleAdditive

/-! # Polynomial extension of compact intertwiners to the complex group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}

def Covers (s : PolarOrbit.Cover G C) (ρ : K → G) : Prop :=
  ∀ k ∈ C.compactGroup, ∃ l, s.rep (ρ l) = k

variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {d₀ : Compatible s u₀} {d : Compatible s u₁} {d₂ : Compatible s u₂}

theorem intertwine (hc : Covers s ρ) (ha : d.Algebraic) (hb : d₂.Algebraic)
    (q : M →ₗ[Poly V] N) (hq : ∀ k x, q (u₁ (ρ k) x) = u₂ (ρ k) (q x)) :
    ∀ g x, q (u₁ g x) = u₂ g (q x) := by
  intro g x
  obtain ⟨F,hF,h₁⟩ := ha x
  obtain ⟨T,hT,h₂⟩ := hb (q x)
  have he := ((hF.post (q.restrictScalars ℂ)).sub hT).compact_eq C 0
  have hz : (q.restrictScalars ℂ) (F (Infinitesimal.point (s.rep g).toLinearMap)) -
      T (Infinitesimal.point (s.rep g).toLinearMap) = 0 := by
    apply he _ _ (s.compact g)
    intro k hk
    obtain ⟨l,rfl⟩ := hc k hk
    simp only [h₁,h₂,Compatible.twist_apply,map_smul,restrictScalars_apply,hq,sub_self]
  rw [h₁,h₂,Compatible.twist_apply,Compatible.twist_apply,map_smul,restrictScalars_apply,
    ← smul_sub,smul_eq_zero] at hz
  apply sub_eq_zero.mp
  refine hz.resolve_left fun h ↦ ?_
  have ht := congrArg s.vacuum (mul_inv_cancel g)
  rw [map_mul,h,zero_mul,map_one] at ht
  exact zero_ne_one ht

theorem extends_stable (hc : Covers s ρ) (ha : d.Algebraic) {U : Submodule (Poly V) M}
    (h : Moment.Stable (u₁ ∘ ρ) U) : Moment.Stable u₁ U := by
  intro g x hx
  obtain ⟨F,hF,h₁⟩ := ha x
  have he : F (Infinitesimal.point (s.rep g).toLinearMap) ∈ U.restrictScalars ℂ := by
    apply hF.compact_mem C _ _ _ (s.compact g)
    intro k hk
    obtain ⟨l,rfl⟩ := hc k hk
    rw [h₁,Compatible.twist_apply]
    exact (U.restrictScalars ℂ).smul_mem _ (h l x hx)
  have hz := (U.restrictScalars ℂ).smul_mem (s.vacuum g⁻¹) he
  rw [h₁,Compatible.twist_apply,smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul] at hz
  exact hz

end BMSZ.Analysis.SectionTen.Moment.Cycle

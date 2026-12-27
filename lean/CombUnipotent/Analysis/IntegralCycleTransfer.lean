import CombUnipotent.Analysis.IntegralCycleExtension

/-! # Algebraic extensions on compact-equivariant subquotients -/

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
variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {d₀ : Compatible s u₀} {d : Compatible s u₁} {d₂ : Compatible s u₂}

/- Transport the algebraic action to an isomorphic polynomial module. -/
omit [FiniteDimensional ℂ V] in
theorem transport (ha : d.Algebraic) (e : M ≃ₗ[Poly V] N)
    (he : ∀ k x, e (u₁ (ρ k) x) = t k (e x)) :
    ∃ u : G → N →+ N, u ∘ ρ = t ∧ ∃ h : Compatible s u, h.Algebraic := by
  let u (g : G) := e.toLinearMap.toAddMonoidHom.comp
    ((u₁ g).comp e.symm.toLinearMap.toAddMonoidHom)
  have hu (g : G) (x : N) : u g x = e (u₁ g (e.symm x)) := rfl
  have hc : Compatible s u := by
    constructor
    · intro x; rw [hu,d.one,e.apply_symm_apply]
    · intro g h x; rw [hu,hu,hu,d.mul,e.symm_apply_apply]
    · intro g c x
      rw [hu,hu,show e.symm (c • x) = c • e.symm x from
        (e.symm.restrictScalars ℂ).map_smul _ _,d.linear]
      exact (e.restrictScalars ℂ).map_smul _ _
    · intro g p x; rw [hu,hu,map_smul,d.semi,map_smul]
  refine ⟨u,funext fun k ↦ AddMonoidHom.ext fun x ↦ ?_,hc,fun x ↦ ?_⟩
  · rw [Function.comp_apply,hu,he,e.apply_symm_apply]
  obtain ⟨F,hF,h⟩ := ha (e.symm x)
  refine ⟨_,hF.post (e.toLinearMap.restrictScalars ℂ),fun g ↦ ?_⟩
  rw [h,d.twist_apply,hc.twist_apply,map_smul,hu]
  rfl

theorem subquotient (hc : Covers s ρ) (ha : d.Algebraic)
    (e : Seq (S := Poly V) v (u₁ ∘ ρ) t) :
    (∃ u : G → L →+ L, u ∘ ρ = v ∧ ∃ h : Compatible s u, h.Algebraic) ∧
    (∃ u : G → N →+ N, u ∘ ρ = t ∧ ∃ h : Compatible s u, h.Algebraic) := by
  have hj : Moment.Stable u₁ e.j.range := by
    apply extends_stable hc ha
    rintro k x ⟨y,rfl⟩
    exact ⟨v k y,e.left k y⟩
  have hq : Moment.Stable u₁ e.q.ker := e.exact ▸ hj
  constructor
  · let i := LinearEquiv.ofInjective e.j e.inj
    apply transport (ρ := ρ) (ha.subspace hj) i.symm
    intro k y
    apply i.injective
    rw [i.apply_symm_apply]
    apply Subtype.ext
    change (u₁ ∘ ρ) k y.val = e.j (v k (i.symm y))
    rw [e.left,show e.j (i.symm y) = y.val from congrArg Subtype.val (i.apply_symm_apply y)]
  apply transport (ρ := ρ) (ha.quotient hq) (e.q.quotKerEquivOfSurjective e.onto)
  intro k z
  obtain ⟨y,rfl⟩ := e.q.ker.mkQ_surjective z
  exact e.right k y

end BMSZ.Analysis.SectionTen.Moment.Cycle

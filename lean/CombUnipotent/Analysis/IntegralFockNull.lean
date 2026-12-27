import CombUnipotent.Analysis.IntegralFockRotate
import CombUnipotent.Analysis.IntegralFockGeneration
import CombUnipotent.Analysis.IntegralFockPull

/-! # Finiteness in the polarized classical matrix model without a stable range -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module MvPolynomial BMSZ.ClassicalSpace

variable {ι V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

structure Chart [FiniteDimensional ℂ W] (P : ClassicalSpace W) (Q : ClassicalSpace V)
    (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)) : Prop where
  dual : P.IsHoweDual Q
  polarized : ∀ z, β z ∈ P.polarization Q
  injective : Function.Injective β
  adj : ∀ z, α z = P.bilAdjoint Q (β z)

namespace Chart

variable [FiniteDimensional ℂ W] [Fintype ι] [Algebra (Poly W) (Pol ι)]
  (C : Chart P Q α β) (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)

include C hβ

theorem eval_creation (z : ι → ℂ) (u : Coordinate W) :
    eval z (creation u) = u (P.momentLeft Q (β z)) := by
  rw [creation,hβ]
  change eval z (aeval (quadratic β α) (MvPolynomial.X u)) = _
  rw [aeval_X,← aeval_eq_eval,quadratic_eval,C.adj]
  rfl

theorem rotates [FiniteDimensional ℂ V] (z : ι → ℂ)
    (hz : ∀ u : Coordinate W, eval z (creation u) = 0) (d : ℕ) (hd : 0 < d) :
    ∃ g ∈ Q.compactGroup, ∃ c : ℂ, c^d ≠ 1 ∧ β (c • z) = howeAction (1,g) (β z) := by
  have hm : P.momentLeft Q (β z) = 0 :=
    (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun u ↦ (C.eval_creation hβ z u).symm.trans (hz u)
  let U := LinearMap.range (β z)
  have hl : ∀ x ∈ U, Q.L x ∈ U := by
    rintro _ ⟨x,rfl⟩
    rw [Q.L_eq_phase_S,(P.mem_polarization_iff Q C.dual _).mp (C.polarized z)]
    exact U.smul_mem _ ⟨-P.S x,map_neg _ _⟩
  have hb : ∀ x ∈ U, ∀ y ∈ U, Q.B x y = 0 := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [← P.bilAdjoint_spec Q]
    change P.B x (P.momentLeft Q (β z) y) = 0
    rw [hm,LinearMap.zero_apply,map_zero]
  obtain ⟨c,hc,hn⟩ := phase_nontrivial d hd
  obtain ⟨g,hg,he⟩ := rotate Q U hl hb c hc
  refine ⟨g,hg,c,hn,?_⟩
  rw [map_smul]
  ext x
  exact (he _ ⟨x,rfl⟩).symm

end Chart

variable {K G M : Type*} [Group K] [TopologicalSpace K]
  [Algebra (Poly V) (Pol ι)] [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  {a : G → Pol ι → Pol ι} {u : G → M →+ M}

namespace Covariant

variable (D : Covariant K V a u)

theorem untwist (k : K) (q : Module.End ℂ (ι → ℂ)) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ (z : ι → ℂ) p, eval z (a (D.incl k) p) = c * eval (q z) p)
    (z : ι → ℂ) (p : Pol ι) : eval z (D.ring.op k p) = eval (q z) p := by
  have he := congrArg (eval z) (D.semi k p 1)
  rw [mul_one,D.first,D.first,map_mul,h,h,map_one,mul_one,mul_comm c] at he
  exact mul_right_cancel₀ hc he.symm

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  [Algebra (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) ℂ (Pol ι)] [IsScalarTower ℂ (Poly V) M]
  [CompactSpace K] [IsTopologicalGroup K] [Module.Finite (Poly V) M]

theorem lemma_8_3_classical (C : Chart P Q α β)
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α) (s : K → V ≃ₗ[ℂ] V)
    (hs : ∀ k, s k ∈ Q.isometryGroup) (ho : ∀ g ∈ Q.compactGroup, ∃ k, s k = g)
    (ha : ∀ k, ∃ q : Module.End ℂ (ι → ℂ), ∃ c : ℂ, c ≠ 0 ∧
      (∀ z, β (q z) = howeAction (1,s k) (β z)) ∧
      ∀ (z : ι → ℂ) p, eval z (a (D.incl k) p) = c * eval (q z) p) :
    Module.Finite (Poly W) (Theta (Poly V) (Poly W) a u) := by
  apply D.lemma_8_3 (of_pullback β α hβ)
  · intro k v
    obtain ⟨q,c,hc,hq,h⟩ := ha k
    apply MvPolynomial.funext
    intro z
    rw [D.untwist k q hc h,C.eval_creation hβ,C.eval_creation hβ,hq,
      P.momentLeft_howeAction Q P.isometryGroup.one_mem (hs k)]
    rfl
  · intro z hz d hd
    obtain ⟨g,hg,c,hc,hg'⟩ := C.rotates hβ z hz d hd
    obtain ⟨k,rfl⟩ := ho g hg
    obtain ⟨q,b,hb,hq,h⟩ := ha k
    have he : q z = c • z := C.injective ((hq z).trans hg'.symm)
    exact ⟨k,c,hc,fun p ↦ by rw [D.untwist k q hb h,he]⟩

end Covariant
end BMSZ.Analysis.SectionTen.Moment.Fock

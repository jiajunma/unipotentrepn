import CombUnipotent.Analysis.IntegralFockMatrix

/-! # Finite generation from the algebraic source module in all dimensions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

variable {V W G H ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)



variable {M : Type*} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {u : G → M →+ M} (d : Compatible s u)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)] in
theorem tensor_twist (g : G) (p : MvPolynomial ι ℂ) (m : M) :
    U.underlying g p ⊗ₜ[Poly V] twisted d g m = a g p ⊗ₜ[Poly V] u g m := by
  change U.plain g p ⊗ₜ[Poly V] (s.vacuum g • u g m) = _
  rw [← TensorProduct.smul_tmul,U.plain_cancel]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)] in
theorem shift :
    diagonal (Poly V) (Poly W) U.underlying (twisted d) = diagonal (Poly V) (Poly W) a u := by
  simp only [diagonal,U.tensor_twist d]

include U d in
theorem lemma_8_3 [Module.Finite (Poly V) M] (ha : d.Algebraic) (C : Fock.Chart P Q α β)
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α) :
    Module.Finite (Poly W) (Theta (Poly V) (Poly W) a u) := by
  obtain ⟨_,_,_,_,hc⟩ := Q.compact_topology
  choose l hl using fun k : Q.compactGroup ↦ s.onto k.val ⟨k.prop.1.1,k.prop.2⟩
  let D := U.averaging d hc l hl ha (LinearMap.ker_eq_bot.mpr C.injective) C.adj hα
  unfold Theta
  rw [← U.shift d]
  refine D.lemma_8_3_classical C hβ (fun k ↦ s.rep (l k)⁻¹) (fun _ ↦ (s.compact _).1) ?_ ?_
  · intro g hg
    refine ⟨(⟨g,hg⟩ : Q.compactGroup)⁻¹,?_⟩
    rw [map_inv,hl]
    exact inv_inv g
  intro k
  obtain ⟨q,hq,h⟩ := U.plain_eval (l k)
  exact ⟨q,1,one_ne_zero,hq,fun z p ↦ (h z p).trans (one_mul _).symm⟩

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions

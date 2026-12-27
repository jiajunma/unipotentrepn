import CombUnipotent.Analysis.IntegralFockUntwisted

/-! # Algebraicity after removing the vacuum scalar from the Fock action -/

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



variable [FiniteDimensional ℂ V] [Fintype ι]

omit [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)] in
theorem variable_expr (hi : LinearMap.ker β = ⊥)
    (q : G → Module.End ℂ (ι → ℂ))
    (hq : ∀ g z, β (q g z) = howeAction (1,s.rep g⁻¹) (β z))
    (i : ι) :
    ∃ F, Expression F ∧ ∀ g, F (Infinitesimal.point (s.rep g).toLinearMap) =
      Fock.variablePull (q g) i := by
  obtain ⟨l,hl⟩ := β.exists_leftInverse_of_injective hi
  let e (j : ι) := fun k ↦ if j = k then (1:ℂ) else 0
  let u (j : ι) : Coordinate V := (LinearMap.proj (R := ℂ) i).comp (l.comp
    (((LinearMap.llcomp ℂ W V V).flip (β (e j))).comp (Q.bilAdjoint Q)))
  have hu (g : G) (j : ι) : u j (s.rep g).toLinearMap = q g (e j) i := by
    change l ((Q.bilAdjoint Q (s.rep g).toLinearMap).comp (β (e j))) i = _
    rw [← inv_rep]
    have hy : (s.rep g⁻¹).toLinearMap.comp (β (e j)) = β (q g (e j)) := (hq _ _).symm
    rw [hy]
    exact congrFun (DFunLike.congr_fun hl (q g (e j))) _
  let F (z : Coordinate V → ℂ) := ∑ j, z (u j) • (X j : MvPolynomial ι ℂ)
  refine ⟨F,Expression.sum _ (fun j ↦ Expression.smul (Scalar.coord _) (Expression.constant _)),?_⟩
  intro g
  apply Finset.sum_congr rfl
  intro j _
  change u j (s.rep g).toLinearMap • (X j : MvPolynomial ι ℂ) = X j * C (q g (e j) i)
  rw [hu,mul_comm,C_mul']

include U

theorem polynomial (hi : LinearMap.ker β = ⊥) (p : MvPolynomial ι ℂ) :
    ∃ F, Expression F ∧ ∀ g, a g p = s.vacuum g • F (Infinitesimal.point (s.rep g).toLinearMap) := by
  choose q hq hh using U.source
  have he (r : MvPolynomial ι ℂ) :
      ∃ F, Expression F ∧ ∀ g, F (Infinitesimal.point (s.rep g).toLinearMap) =
        aeval (Fock.variablePull (q g)) r := by
    induction r using MvPolynomial.induction_on with
    | C c => exact ⟨_,Expression.constant (C c),fun _ ↦ (aeval_C _ _).symm⟩
    | add r t hr ht =>
      obtain ⟨f,hf,hf'⟩ := hr
      obtain ⟨v,hv,hv'⟩ := ht
      exact ⟨_,hf.add hv,fun g ↦ by simp only [map_add,hf',hv']⟩
    | mul_X r i hr =>
      obtain ⟨f,hf,hf'⟩ := hr
      obtain ⟨v,hv,hv'⟩ := variable_expr hi q hq i
      refine ⟨_,Expression.pair (LinearMap.mul ℂ _) hf hv,fun g ↦ ?_⟩
      rw [map_mul,aeval_X,← hf',← hv']
      rfl
  obtain ⟨f,hf,hf'⟩ := he p
  exact ⟨f,hf,fun g ↦ by rw [Fock.pull_formula (hh g),hf',C_mul']⟩

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions

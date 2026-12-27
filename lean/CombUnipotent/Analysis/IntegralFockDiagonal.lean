import CombUnipotent.Analysis.IntegralFockAlgebraic

/-! # Equality of the compact and complexified source coinvariant relations -/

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

omit [FiniteDimensional ℂ W] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)] in
include U in
theorem orbit (ha : d.Algebraic) (hi : LinearMap.ker β = ⊥)
    (p : MvPolynomial ι ℂ) (x : M) :
    ∃ F, Expression F ∧ ∀ g, F (Infinitesimal.point (s.rep g).toLinearMap) =
      a g p ⊗ₜ[Poly V] u g x := by
  obtain ⟨f,hf,he⟩ := U.plain_polynomial hi p
  obtain ⟨h,hh,hx⟩ := ha x
  refine ⟨_,Expression.pair (Fock.pureTensor V) hf hh,fun g ↦ ?_⟩
  rw [he,hx]
  exact U.tensor_twist d g p x

variable {K : Type*}

omit [FiniteDimensional ℂ W] in
include U d in
theorem diagonal_eq (ha : d.Algebraic) (hi : LinearMap.ker β = ⊥)
    (j : K → G) (hj : ∀ g ∈ Q.compactGroup, ∃ k, s.rep (j k) = g) :
    diagonal (Poly V) (Poly W) a u = diagonal (Poly V) (Poly W) (a ∘ j) (u ∘ j) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,p,x,rfl⟩
    obtain ⟨F,hF,h⟩ := U.orbit d ha hi p x
    let S := (diagonal (Poly V) (Poly W) (a ∘ j) (u ∘ j)).restrictScalars ℂ
    rw [← h]
    apply (hF.sub (Expression.constant (p ⊗ₜ[Poly V] x))).compact_mem Q S _ _ (s.compact g)
    intro l hl
    obtain ⟨k,rfl⟩ := hj l hl
    rw [h]
    exact Submodule.subset_span (s := {z | ∃ k p x, a (j k) p ⊗ₜ[Poly V] u (j k) x -
      p ⊗ₜ[Poly V] x = z}) ⟨k,p,x,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨k,p,x,rfl⟩
  exact Submodule.subset_span ⟨j k,p,x,rfl⟩

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions

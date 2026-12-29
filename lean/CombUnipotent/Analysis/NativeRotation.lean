import CombUnipotent.Analysis.IntegralFockNull

/-!
# Rotations of the other null fibre on the same polarization

The bilinear adjoint of a polarized map preserves the normalized
grading. Its double adjoint is the negative of the map. Rotate the
image of this adjoint, retaining the sign and the original polarization.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Chart

open Module MvPolynomial BMSZ.ClassicalSpace

variable {ι V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] [Fintype ι]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  (C : Chart P Q α β) [Algebra (Poly V) (Pol ι)]
  (hα : algebraMap (Poly V) (Pol ι) = pullback α β)

include C hα

omit [FiniteDimensional ℂ V] in
theorem eval_source (z : ι → ℂ) (u : Coordinate V) :
    eval z (creation u) = u (P.momentRight Q (β z)) := by
  rw [creation, hα]
  change eval z (aeval (quadratic α β) (MvPolynomial.X u)) = _
  rw [aeval_X, ← aeval_eq_eval, quadratic_eval, C.adj]
  rfl

theorem rotates_target (z : ι → ℂ)
    (hz : ∀ u : Coordinate V, eval z (creation u) = 0) (d : ℕ) (hd : 0 < d) :
    ∃ g ∈ P.compactGroup, ∃ c : ℂ, c^d ≠ 1 ∧ β (c • z) = howeAction (g,1) (β z) := by
  have hm : P.momentRight Q (β z) = 0 :=
    (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun u ↦ (C.eval_source hα z u).symm.trans (hz u)
  let U := LinearMap.range (P.bilAdjoint Q (β z))
  have hl : ∀ x ∈ U, P.L x ∈ U := by
    rintro _ ⟨x,rfl⟩
    rw [P.L_eq_phase_S, (P.mem_polarization_iff_adjoint Q C.dual _).mp (C.polarized z)]
    exact U.smul_mem _ ⟨Q.S x, rfl⟩
  have hb : ∀ x ∈ U, ∀ y ∈ U, P.B x y = 0 := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [P.bilAdjoint_spec_left Q C.dual]
    change -Q.B x (P.momentRight Q (β z) y) = 0
    rw [hm, LinearMap.zero_apply, map_zero, neg_zero]
  obtain ⟨c, hc, hn⟩ := phase_nontrivial d hd
  obtain ⟨g, hg, he⟩ := rotate P U hl hb c hc
  refine ⟨g, hg, c, hn, ?_⟩
  have adj : P.bilAdjoint Q (β (c • z)) =
      P.bilAdjoint Q (howeAction (g,1) (β z)) := by
    rw [map_smul, map_smul, P.bilAdjoint_howeAction Q hg.1.1 Q.isometryGroup.one_mem]
    ext x
    exact (he _ ⟨x, rfl⟩).symm
  have eq := congrArg (Q.bilAdjoint P) adj
  rwa [P.bilAdjoint_bilAdjoint Q C.dual, P.bilAdjoint_bilAdjoint Q C.dual, neg_inj] at eq

end BMSZ.Analysis.SectionTen.Moment.Fock.Chart

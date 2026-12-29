import CombUnipotent.Analysis.IntegralCycleFamilyNilRanks

/-!
# Transfer of nilpotent support for rectangular moment maps

The full lift needs no orbit comparison. Nilpotence of the two compositions
is equivalent in every pair of dimensions, including dimension zero.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.FamilyBounds OrbitFibre OrbitFibre.Polarized

universe u
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {ι : Type u} [Fintype ι]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {xs : DualPart}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

theorem Below.nil_transfer (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] V)
    (h : Below (b.comp a) (List.replicate (finrank ℂ V) 1)) :
    Below (a.comp b) (List.replicate (finrank ℂ W) 1) := by
  have hr : powerRank (b.comp a) (finrank ℂ V) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using h (finrank ℂ V))
  have hv : (b.comp a) ^ finrank ℂ V = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
  apply NilSupport.below
  have ht : (a.comp b) ^ (finrank ℂ V + 1) = 0 := by
    rw [power_comp,hv,LinearMap.zero_comp,LinearMap.comp_zero]
  apply LinearMap.ker_eq_top.mp
  exact top_unique ((LinearMap.ker_eq_top.mpr ht).symm.le.trans
    (Module.End.ker_pow_le_ker_pow_finrank _ _))

variable [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]

theorem OrbitFibre.Polarized.nil_radical (c : Polarized P Q xs α β) :
    (output P (List.replicate (finrank ℂ W) 1)).map (algebraMap (Poly W) (MvPolynomial ι ℂ)) ≤
    ((output Q (List.replicate (finrank ℂ V) 1)).map
      (algebraMap (Poly V) (MvPolynomial ι ℂ))).radical := by
  rw [c.source_map,c.target_map,← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
    Ideal.map_le_iff_le_comap]
  intro g hg
  apply Ideal.mem_comap.mpr
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  rw [pullback_eval]
  have ht : (α z).comp (β z) ∈ P.p := by
    rw [c.adj]
    exact P.momentLeft_mem_p Q c.dual (β z) (c.polarized z)
  apply hg _ ht
  apply Below.nil_transfer
  apply below_of_zero (D := Q.p)
  intro p hp
  rw [← pullback_eval]
  exact mem_zeroLocus_iff.mp hz _ (Ideal.mem_map_of_mem _ hp)

variable [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  {G : Type*} {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {M : Type u} [AddCommGroup M] [Module (Poly V) M] {v : G → M →+ M}

theorem OrbitFibre.Polarized.nil_bound (c : Polarized P Q xs α β) {r : ℕ}
    (hr : power M (output Q (List.replicate (finrank ℂ V) 1)) r = ⊥) :
    ∃ n, power (Theta (Poly V) (Poly W) a v) (output P (List.replicate (finrank ℂ W) 1)) n = ⊥ := by
  obtain ⟨l,hl⟩ := Transport.of_radical c.nil_radical (Ideal.fg_of_isNoetherianRing _)
  exact ⟨l*r,Image.bounded _ hl (diagonal _ _ a v).mkQ_surjective hr⟩

end BMSZ.Analysis.SectionTen.Moment

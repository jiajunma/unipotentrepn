import CombUnipotent.Analysis.IntegralInfinitesimalLift

/-! # Proposition 8.10 on the actual polarized space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

open ClassicalSpace.MomentTangent
variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {xs : DualPart}
  {b : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  {a : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {x v : ι → ℂ}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem pullback_zero {I : Ideal (Poly W)}
    (hm : I.map (pullback a b) ≤ Jacobian.maxAt x) :
    ∀ p ∈ I, ev ((b x).comp (a x)) p = 0 := by
  intro p hp
  rw [← pullback_eval,aeval_eq_eval]
  exact RingHom.mem_ker.mp (hm (Ideal.mem_map_of_mem _ hp))

theorem open_locus
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    {T : Module.End ℂ V} (ht : HasColumns T xs) :
    ∃ d : Poly V, ev T d = 1 ∧ ∀ z, eval z (pullback b a d) ≠ 0 →
      Below (C.momentRight D (b z)) (DualPart.momentDescent xs (finrank ℂ W)) →
      HasColumns (C.momentLeft D (b z)) xs := by
  obtain ⟨d,he,hh⟩ := open_ranks ht
  refine ⟨d,he,?_⟩
  intro z hz hy
  rw [← aeval_eq_eval,pullback_eval,ha] at hz
  exact hh _ (Below.transfer _ _ h ht.size hy) hz

theorem proposition_8_10 (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (hi : ker b = ⊥)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    {T : Module.End ℂ V} (ht : HasColumns T xs) :
    ∃ d : Poly V, ev T d ≠ 0 ∧ OrbitFibre.RadicalOff
      ((rankIdeal (D.p : Set (Module.End ℂ W)) (DualPart.momentDescent xs (finrank ℂ W))).map
        (pullback a b)) (pullback b a d) := by
  obtain ⟨d,he,hh⟩ := open_locus ha h ht
  refine ⟨d,he.symm ▸ one_ne_zero,polar_reduced a b ?_ ?_⟩
  · intro z
    rw [ha]
    exact C.momentRight_mem_p D hd (b z)
      (by rw [← hs]; exact mem_range_self _ _)
  apply Jacobian.reduced
  intro z hm hz
  have hy := below_of_zero (pullback_zero hm)
  rw [ha] at hy
  exact lift_at_point hd hs hi ha h (hh z hz hy) hy

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal

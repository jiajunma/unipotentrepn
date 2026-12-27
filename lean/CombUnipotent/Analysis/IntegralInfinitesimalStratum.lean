import CombUnipotent.Analysis.IntegralInfinitesimalConstraints

/-! # The two moment constraints at once -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

open ClassicalSpace.MomentTangent
variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {xs : DualPart}
  {b : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  {a : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {x v : ι → ℂ}

omit [FiniteDimensional ℂ W] [Fintype ι] in
theorem target_commutes {p : Module.End ℂ V} {q : Module.End ℂ W}
    (ha : ∀ z, a z = C.bilAdjoint D (b z)) (hp : p ∈ C.g) (hq : q ∈ D.g)
    (F : Module.End ℂ (ι → ℂ)) (hF : ∀ z, b (F z) = variation (b z) p q)
    (z : ι → ℂ) : (a (F z)).comp (b z) + (a z).comp (b (F z)) =
      p * ((a z).comp (b z)) - ((a z).comp (b z)) * p := by
  rw [ha,ha,hF]
  ext y
  rw [LinearMap.add_apply,LinearMap.comp_apply,var_adjoint hp hq,LinearMap.comp_apply,
    variation,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,map_sub,
    LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.comp_apply,
    LinearMap.comp_apply]
  abel

theorem stratum_reduced (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (hi : ker b = ⊥)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    {I : Ideal (Poly W)} {J : Ideal (Poly V)}
    (hI : Preserved I) (hJ : Preserved J)
    (hr : rankIdeal Set.univ (DualPart.momentDescent xs (finrank ℂ W)) ≤ I)
    {d : MvPolynomial ι ℂ}
    (hopen : ∀ z, I.map (pullback a b) ⊔ J.map (pullback b a) ≤ Jacobian.maxAt z →
      eval z d ≠ 0 → HasColumns (C.momentLeft D (b z)) xs) :
    OrbitFibre.RadicalOff (I.map (pullback a b) ⊔ J.map (pullback b a)) d := by
  apply Jacobian.reduced
  intro z hm hz A hA
  have hh : (rankIdeal Set.univ (DualPart.momentDescent xs (finrank ℂ W))).map (pullback a b) ≤
      I.map (pullback a b) ⊔ J.map (pullback b a) :=
    le_trans (Ideal.map_mono hr) le_sup_left
  have hy := below_of_zero (pullback_zero (hh.trans hm))
  rw [ha] at hy
  obtain ⟨p,hp,q,hq,he⟩ := point_motion hd hs ha h (hopen z hm hz) hy (restrict_probe hh hA)
  obtain ⟨F,hF⟩ := lift_variation hd hs hi hp hq
  have hv := (ker_eq_bot.mp hi) ((hF z).trans he.symm)
  refine ⟨linearField F,stable_sup ?_ ?_,fun i ↦
    ((linearField_jet F z).coord i).trans (congrFun hv i)⟩
  · apply restrict_field a b hI le_sup_left hm hA F q hv
    intro z
    rw [ha,ha,hF]
    exact orbit_derivative hp.1 hq.1
  exact restrict_field b a hJ le_sup_right hm hA F p hv (target_commutes ha hp.1 hq.1 F hF)

theorem fixed_target (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (hi : ker b = ⊥)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    {I : Ideal (Poly W)} (hI : Preserved I)
    (hr : rankIdeal Set.univ (DualPart.momentDescent xs (finrank ℂ W)) ≤ I)
    {T : Module.End ℂ V} (ht : HasColumns T xs) :
    (I.map (pullback a b) ⊔ (RingHom.ker (ev T)).map (pullback b a)).IsRadical := by
  have hd' := stratum_reduced (d := 1) hd hs hi ha h hI (preserved_point T) hr
    (by
      intro z hm _
      have he := at_point (pullback_zero (le_trans le_sup_right hm))
      rw [ha] at he
      change HasColumns ((C.bilAdjoint D (b z)).comp (b z)) xs
      rwa [he])
  intro p hp
  obtain ⟨n,hn⟩ := hd'.clear hp
  rwa [one_pow,one_mul] at hn

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal

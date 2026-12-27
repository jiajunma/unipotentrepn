import CombUnipotent.Analysis.IntegralTangentPolar
import CombUnipotent.Analysis.IntegralThetaIdeal

/-! # Infinitesimal motion of the source orbit and the full orbit locus -/

noncomputable section
namespace BMSZ.ClassicalSpace.MomentTangent
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f b : V →ₗ[ℂ] W}

open BMSZ.Analysis.SectionTen.Moment
variable {xs : DualPart} {p : Module.End ℂ V} {q : Module.End ℂ W}

omit [FiniteDimensional ℂ W] in
theorem orbit_derivative (hp : p ∈ C.g) (hq : q ∈ D.g) :
    derivative C D f (variation f p q) =
      q * C.momentRight D f - C.momentRight D f * q := by
  ext y
  change (variation f p q) (C.bilAdjoint D f y) + f (C.bilAdjoint D (variation f p q) y) =
    q (f (C.bilAdjoint D f y)) - f (C.bilAdjoint D f (q y))
  rw [var_adjoint hp hq,variation,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    map_sub]
  abel

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem commutes_grading (hp : p ∈ C.k) (v : V) : C.S (p v) = p (C.S v) := by
  have h := DFunLike.congr_fun (C.mem_k.mp hp).2 (C.S v)
  rwa [theta_apply,C.S_sq] at h

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem variation_mem (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hp : p ∈ C.k) (hq : q ∈ D.k) :
    variation f p q ∈ C.polarization D := by
  apply (C.mem_polarization_iff D hd _).mpr
  intro x
  simp only [variation,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,
    commutes_grading hq,(C.mem_polarization_iff D hd f).mp hf,commutes_grading hp,map_neg]
  abel

theorem orbit_exact (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hb : b ∈ C.polarization D) (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) :
    (∃ q ∈ D.k, derivative C D f b = q * C.momentRight D f - C.momentRight D f * q) ↔
    ∃ p ∈ C.k, ∃ q ∈ D.k, b = variation f p q := by
  constructor
  · rintro ⟨q,hq,hbq⟩
    have hm := variation_mem hd hf C.k.zero_mem hq
    have hz : derivative C D f (b - variation f 0 q) = 0 := by
      rw [show derivative C D f (b - variation f 0 q) =
            derivative C D f b - derivative C D f (variation f 0 q) by
        ext y
        simp only [derivative,LinearMap.comp_apply,LinearMap.sub_apply,map_sub,LinearMap.add_apply]
        abel,hbq,orbit_derivative C.g.zero_mem hq.1,sub_self]
    obtain ⟨p,hp,r,hr,_,he⟩ := (lemma_8_21 hd hf
      ((C.polarization D).sub_mem hb hm) hx hy h).mp hz
    refine ⟨p,hp,r+q,D.k.add_mem hr hq,?_⟩
    rw [sub_eq_iff_eq_add.mp he]
    ext x
    simp only [variation,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.zero_apply,map_zero,
      LinearMap.add_apply]
    abel
  rintro ⟨p,hp,q,hq,rfl⟩
  exact ⟨_,hq,orbit_derivative hp.1 hq.1⟩

omit [FiniteDimensional ℂ W] in
theorem open_ranks {x : Module.End ℂ V} (hx : HasColumns x xs) :
    ∃ d : Poly V, ev x d = 1 ∧
      ∀ y, Below y xs → ev y d ≠ 0 → HasColumns y xs := by
  have aux (n : ℕ) : ∃ d : Poly V, ev x d = 1 ∧
      ∀ y, ev y d ≠ 0 → powerRank x n ≤ powerRank y n := by
    obtain ⟨f,hf,hu,hr⟩ := Zariski.lower x n
    obtain ⟨d,hd⟩ := write_poly hf
    exact ⟨d,(hd x).trans hu,fun y hy ↦ hr y (by rwa [← hd])⟩
  choose d hd hr using aux
  refine ⟨∏ n ∈ Finset.range xs.length, d n, by simp [map_prod,hd],?_⟩
  intro y hy hn n
  refine le_antisymm (hy n) ?_
  by_cases h : n < xs.length
  · rw [← hx n]
    apply hr
    rw [map_prod] at hn
    exact fun he ↦ hn (Finset.prod_eq_zero (Finset.mem_range.mpr h) he)
  simp [List.drop_eq_nil_of_le (le_of_not_gt h)]

end BMSZ.ClassicalSpace.MomentTangent

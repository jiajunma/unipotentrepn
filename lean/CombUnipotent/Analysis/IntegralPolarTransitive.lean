import CombUnipotent.Analysis.IntegralPolarAdjust

/-! # Transitivity on every nonempty regular fibre and the stabilizer projection -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f g : V →ₗ[ℂ] W}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

open MomentTangent BMSZ.Analysis.SectionTen.Moment

theorem transitive (hd : C.IsHoweDual D)
    (hf : f ∈ C.polarization D) (hg : g ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hl : ker g = ker (C.momentLeft D g))
    (he : C.momentLeft D f = C.momentLeft D g) :
    ∃ i ∈ D.complexK, ∀ x, i (f x) = g x := by
  obtain ⟨e,hf',he',ha⟩ := linear_extension hd hf hg hk hl he
  exact adjust e he' hf' ha

variable {xs : DualPart}

theorem full_image (hd : C.IsHoweDual D)
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W))) :
    ker f = ker (C.momentLeft D f) := by
  rcases h with hn|⟨_,he⟩
  · ext x
    have hu := ker_eq_bot.mp (naive_injective hd hx hn)
    change f x = 0 ↔ C.bilAdjoint D f (f x) = 0
    rw [← map_zero (C.bilAdjoint D f),hu.eq_iff]
  exact rank_kernel hd hx hy he

theorem regular_transitive (hd : C.IsHoweDual D)
    (hf : f ∈ C.polarization D) (hg : g ∈ C.polarization D)
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (hz : Below (C.momentRight D g) (DualPart.momentDescent xs (finrank ℂ W)))
    (he : C.momentLeft D f = C.momentLeft D g) :
    ∃ i ∈ D.complexK, ∀ x, i (f x) = g x :=
  transitive hd hf hg (full_image hd h hx hy) (full_image hd h (he ▸ hx) hz) he

theorem partner (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    {a : V ≃ₗ[ℂ] V} (ha : a ∈ C.complexK)
    (he : a.conj (C.momentLeft D f) = C.momentLeft D f) :
    ∃ i ∈ D.complexK, howeAction (a,i) f = f ∧
      i.conj (C.momentRight D f) = C.momentRight D f := by
  let g := howeAction (a,(1 : W ≃ₗ[ℂ] W)) f
  have hg : g ∈ C.polarization D :=
    (C.howeAction_mem_polarization_iff D ha D.complexK.one_mem f).mpr hf
  have hl : C.momentLeft D g = C.momentLeft D f :=
    (C.momentLeft_howeAction D ha.1 D.isometryGroup.one_mem f).trans he
  have hr : C.momentRight D g = C.momentRight D f :=
    C.momentRight_howeAction D ha.1 D.isometryGroup.one_mem f
  obtain ⟨i,hi,he'⟩ := regular_transitive hd hg hf h (hl.symm ▸ hx) (hr.symm ▸ hy) hy hl
  have hm : howeAction (a,i) f = f := by
    ext x
    exact he' x
  exact ⟨i,hi,hm,(C.momentRight_howeAction D ha.1 hi.1 f).symm.trans
    (congrArg (C.momentRight D) hm)⟩

end BMSZ.ClassicalSpace.PolarOrbit

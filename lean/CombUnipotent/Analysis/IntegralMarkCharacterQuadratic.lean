import CombUnipotent.Analysis.IntegralMarkCharacterNative

/-! # Compact determinant values force a global quadratic character -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Characters
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}

open _root_.ILS
variable {p q r l : ℕ}

open BMSZ.Analysis.Symplectic BMSZ.Analysis.SectionTen.InductionStep

variable (S : Stage)

theorem kernel_restriction (p q : ℕ) (g : S.G) (hg : S.native.cover.proj g = 1) :
    restriction S ⟨g,show S.native.cover.proj g ∈ S.matrix.compact from
      hg.symm ▸ S.matrix.compact.one_mem⟩ p q = 1 := by
  have he (a : ℂ) : gradeDet S.space (S.native.defining.data.rep g).val a = 1 := by
    apply detOn_id
    intro v _
    change (S.matrix.rep (S.native.cover.proj g)).val v = v
    rw [hg,map_one]
    rfl
  change gradeDet S.space (S.native.defining.data.rep g).val 1 ^ p *
    gradeDet S.space (S.native.defining.data.rep g).val (-1) ^ q = _
  rw [he,he,one_pow,one_pow,one_mul]

theorem quadratic (h : OrthogonalSign S) (χ : S.G →* ℂ)
    (he : ∀ k : S.native.K, χ k = restriction S k p q) (g : S.G) :
    χ g * χ g = 1 := by
  have hk (z : S.G) (hz : S.native.cover.proj z = 1) : χ z = 1 :=
    (he _).trans (kernel_restriction S p q z hz)
  obtain ⟨k,b,hg,_,hb,_⟩ := S.matrix.radial (S.native.cover.proj g)
  obtain ⟨c,hc⟩ := S.native.cover.onto k
  obtain ⟨u,hu⟩ := S.native.cover.onto (b 1)
  obtain ⟨v,hv⟩ := S.native.cover.onto S.matrix.L
  have hz : χ (v*u*v⁻¹*u) = 1 := hk _ (by rw [map_mul,map_mul,map_mul,map_inv,hv,hu,hb,inv_mul_cancel])
  have hh : χ u * χ u = 1 := by
    rw [map_mul,map_mul,map_mul,mul_right_comm (χ v),← map_mul, mul_inv_cancel,map_one,one_mul] at hz
    exact hz
  have hj : χ (g * (c*u)⁻¹) = 1 := hk _ (by rw [map_mul,map_inv,map_mul,hc,hu,← hg,mul_inv_cancel])
  have hm : χ g = χ (c*u) := by
    rw [← one_mul (χ (c*u)),← hj,← map_mul,inv_mul_cancel_right]
  have hc' : c ∈ S.native.K := show S.native.cover.proj c ∈ S.matrix.compact from hc.symm ▸ k.prop
  rw [hm,map_mul,mul_mul_mul_comm,hh,mul_one,show χ c = restriction S ⟨c,hc'⟩ p q from he ⟨c,hc'⟩]
  exact native_square S h _ p q

end BMSZ.ClassicalSpace.PolarOrbit.Characters

import CombUnipotent.Analysis.IntegralLeviVariation

/-! # The squared first-variation test annihilates projective velocities -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}


variable {p q : ℂ → Module.End ℂ V} {P Q : Module.End ℂ V}

namespace Variation

theorem conjugate (h : Variation p P) (k : Variation q Q)
    (h₀ : p 0 = 1) (h₁ : q 0 = 1) (L : Module.End ℂ V) :
    Variation (fun z ↦ p z * L * q z) (P * L + L * Q) := by
  simpa only [h₀,h₁,mul_one,one_mul,mul_zero,zero_add,add_zero] using
    (h.product (const L)).product k

theorem scalar_conjugate (h : Variation p (a • 1)) (k : Variation q (b • 1))
    (h₀ : p 0 = 1) (h₁ : q 0 = 1) (he : ∀ z, p z * q z = 1) (L : Module.End ℂ V) :
    Variation (fun z ↦ p z * L * q z) 0 := by
  have hi := h.conjugate k h₀ h₁ L
  rwa [h.inverse h₀ he k,mul_neg,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    add_neg_cancel] at hi

theorem projective (h : Variation p P) (k : Variation q Q)
    (h₀ : p 0 = 1) (h₁ : q 0 = 1) (he : ∀ z, p z * q z = 1)
    (hf : Variation (fun z ↦ f z • p z ^ 2) (a • 1))
    (hg : Variation (fun z ↦ g z • q z ^ 2) (b • 1))
    (hw : ∀ z, f z * g z = 1) (hw₀ : f 0 = 1) (hw₁ : g 0 = 1) (L : Module.End ℂ V) :
    Variation (fun z ↦ p z * L * q z) 0 := by
  have ht : Variation (fun z ↦ p z ^ 2 * L * q z ^ 2) 0 := by
    have hi := hf.scalar_conjugate hg (by rw [hw₀,h₀,one_pow,one_smul])
      (by rw [hw₁,h₁,one_pow,one_smul]) (fun z ↦ by
        rw [smul_mul_assoc,mul_smul_comm,smul_smul,hw,one_smul,pow_two,pow_two,mul_assoc,
          ← mul_assoc (p z) (q z),he,one_mul,he]) L
    simpa only [smul_mul_assoc,mul_smul_comm,smul_smul,hw,one_smul,fun z ↦ mul_comm (g z) (f z)] using hi
  have ht' := ((h.square h₀).conjugate (k.square h₁)
    (by rw [h₀,one_pow]) (by rw [h₁,one_pow]) L).unique ht
  have hd : (2:ℂ) • (P*L+L*Q) = 0 := by
    rw [two_smul,add_add_add_comm,← add_mul,← mul_add]
    exact ht'
  rw [← (smul_eq_zero.mp hd).resolve_left two_ne_zero]
  exact h.conjugate k h₀ h₁ L

end Variation

end BMSZ.Analysis.SectionTen.Moment.Cycle

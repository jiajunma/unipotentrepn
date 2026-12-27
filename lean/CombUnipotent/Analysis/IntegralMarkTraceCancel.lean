import CombUnipotent.Analysis.IntegralMarkTraceSignature

/-! # Cancellation on the entire general linear kernel -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
variable {xs : DualPart} (r : Reading s (C.momentRight D f) E η χ)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hx : HasColumns (C.momentLeft D f) xs)
  (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
  (h : DualPart.RegularDescent xs (finrank ℂ W))

def bWeight (γ : RootType) (z : Signs) : ℤ := (z.1:ℤ) - z.2 + sourceBit γ

theorem bWeight_div (hb : ¬ (γ = .C ∨ γ = .M)) (z : Signs) :
    bdExponent γ z.1 z.2 = bWeight γ z / 2 := by
  cases γ <;> simp_all [sourceBit,bWeight,bdExponent]

omit [FiniteDimensional ℂ V] in
theorem trace_zero_ad (T : Submodule ℂ (Module.End ℂ V)) : tr (ad 0) T = 0 := by
  apply trace_zero
  intro x _
  change 0*x - x*0 = _
  simp

include hd hf hx hy h in
theorem cancellation (ha : Admissible r γ) (hD : D.d = -1)
    (hu : 0 < finrank ℂ (removed C D f 1)) :
    bWeight γ C.gradingSignature + 2 * (r.power 0 1 - r.power 0 (-1)) = 0 := by
  have hk := full_image hd h hx hy
  have hq := scale_deleted hk hd hf hD
  have hm := Joint.lemma_8_23 r hd hf hx hy h (deleted_joint C hq) ha
  have ht : tr (0 : Module.End ℂ V) (C.S.eigenspace 1) = 0 := trace_zero (fun _ _ ↦ rfl)
  rw [vacuumTwice,ht,mul_zero,zero_add,deleted_weight r hq,scale_trace hk hd hf hD,
    trace_zero_ad] at hm
  rw [← add_mul] at hm
  have hp := (mul_eq_zero.mp hm).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu))
  unfold bWeight
  have he : ((C.gradingSignature.1:ℂ) - C.gradingSignature.2 + sourceBit γ) +
      2 * ((r.power 0 1 : ℂ) - r.power 0 (-1)) = 0 := by
    rw [add_assoc,hp]
  exact_mod_cast he

include hd hf hx hy h in
theorem deleted_cancellation (ha : Admissible r γ) (hg : C.d = ordinaryGrade (ordinary γ)) :
    DeletedWeight (f := f) r γ C.gradingSignature := by
  intro hD hu
  have hb : ¬(γ = .C ∨ γ = .M) := by
    intro h'
    rw [hd.d_eq,hg,ordinaryGrade_root,ite_eq_left h'] at hD
    norm_num at hD
  have he := cancellation r hd hf hx hy h ha hD hu
  rw [bWeight_div hb]
  omega

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

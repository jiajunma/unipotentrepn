import CombUnipotent.AC.PolarDifferential

/-! # The source differential over a regular target orbit with excess zero or one -/

noncomputable section
namespace BMSZ.AC
open Module LinearMap Orbit Orbit.Levi ClassicalSpace ClassicalSpace.MomentTangent
open Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {f b : W →ₗ[ℂ] V}
  {A : Module.End ℂ V} {xs : DualPart}

namespace SourceMoment

/-- A nondegenerate joint image with a complement of dimension at most
one. The calculation uses the skew identity on a generator and works
also when the generator is zero. -/
theorem line (hk : ker f = ker (P.momentLeft Q f))
    (hdim : finrank ℂ (ker (P.bilAdjoint Q f)) ≤ 1) (ha : A ∈ Q.g) :
    VanishingBlock P Q f A := by
  let D := ker (P.bilAdjoint Q f)
  obtain ⟨u,hu⟩ := finrank_le_one_iff.mp hdim
  have gen (w : V) (hw : w ∈ D) : ∃ c : ℂ, c • u.val = w := by
    obtain ⟨c,hc⟩ := hu ⟨w,hw⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  have ht : A u.val ∈ range f ⊔ D := by
    rw [(P.isCompl_range_ker_bilAdjoint Q f hk).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨_,⟨x,rfl⟩,w,hw,he⟩ := Submodule.mem_sup.mp ht
  obtain ⟨c,rfl⟩ := gen w hw
  have hz : Q.B (f x) u.val = 0 := by rw [← P.bilAdjoint_spec,mem_ker.mp u.prop,map_zero]
  have hz' : Q.B u.val (f x) = 0 := by rw [Q.B_swap (f x),hz,mul_zero]
  have hh : Q.B u.val (A u.val) = 0 := by
    have hs := ha u.val u.val
    rw [← he] at hs ⊢
    simp only [map_add,LinearMap.add_apply,LinearMap.map_smul,LinearMap.smul_apply,
      hz,hz',zero_add] at hs ⊢
    linear_combination (1/2 : ℂ) * hs
  intro z hz y hy
  obtain ⟨a,rfl⟩ := gen z hz
  obtain ⟨b,rfl⟩ := gen y hy
  rw [map_smul,LinearMap.map_smul,LinearMap.smul_apply,map_smul,hh,smul_zero,smul_zero]

/-- Only the upper rank inequalities for the source are needed. -/
theorem excess (hd : P.IsHoweDual Q)
    (h : DualPart.RegularDescent xs (finrank ℂ V))
    (hx : P.momentLeft Q f ∈ shape P xs)
    (hy : P.momentRight Q f ∈ shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V))) :
    ker f = ker (P.momentLeft Q f) ∧
    finrank ℂ (ker (P.bilAdjoint Q f)) = finrank ℂ V - xs.tail.sum := by
  have hk := PolarOrbit.full_image hd h hx.2 (closure_rank _ _ hy).2
  have ht := hx.2 1
  rw [powerRank,pow_one,List.drop_one] at ht
  have hv := (P.bilAdjoint Q f).finrank_range_add_finrank_ker
  rw [adjoint_rank hd] at hv
  have hw := f.finrank_range_add_finrank_ker
  rw [hk] at hw
  have hl := (P.momentLeft Q f).finrank_range_add_finrank_ker
  exact ⟨hk,by omega⟩

theorem small_excess (hd : P.IsHoweDual Q)
    (h : DualPart.RegularDescent xs (finrank ℂ V))
    (hx : P.momentLeft Q f ∈ shape P xs)
    (hy : P.momentRight Q f ∈ shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V)))
    (he : finrank ℂ V - xs.tail.sum ≤ 1) :
    (∀ A ∈ Q.g, ∃ b, derivative P Q f b = A) ∧
    (f ∈ P.polarization Q → ∀ A ∈ Q.p, ∃ b ∈ P.polarization Q, derivative P Q f b = A) := by
  obtain ⟨hk,hr⟩ := excess hd h hx hy
  rw [← hr] at he
  refine ⟨fun _ ha ↦ lift hd ha (line hk he ha),?_⟩
  intro hf A ha
  exact (polar_image_iff hd hf ha).mpr (line hk he ha.1)

end SourceMoment

end BMSZ.AC

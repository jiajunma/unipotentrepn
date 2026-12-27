import CombUnipotent.Analysis.IntegralFibreOrbit
import Mathlib.RingTheory.Localization.Ideal

/-! # Descent to the reduced open orbit and disappearance of higher ideal layers -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module TensorProduct
open scoped Classical TensorProduct

variable {R S A M N : Type*} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R A] [Algebra S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {I : Ideal R} {J : Ideal S} {p : A ⊗[R] M →ₗ[S] N}

theorem killed_on_image (ho : Function.Surjective p) (hi : I ≤ Module.annihilator R M)
    {s : S} (hs : algebraMap S A s ∈ I.map (algebraMap R A)) :
    s ∈ Module.annihilator S N := by
  apply Module.mem_annihilator.mpr
  intro n
  obtain ⟨z,rfl⟩ := ho n
  rw [← map_smul]
  suffices h : s • z = 0 by rw [h,map_zero]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,hx,hy,add_zero]
  | tmul x y =>
    rw [smul_tmul']
    have hx : s • x ∈ multiple A I := by
      rw [multiple,Ideal.smul_top_eq_map,Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ hs
    refine Submodule.smul_induction_on (p := fun w : A ↦ (w ⊗ₜ[R] y) = 0) hx ?_ ?_
    · intro r hr x _
      rw [TensorProduct.smul_tmul,Module.mem_annihilator.mp (hi hr),tmul_zero]
    · intro a b ha hb
      rw [add_tmul,ha,hb,add_zero]

/-- The affine form of reducedness on a principal neighbourhood. -/
def RadicalOff (I : Ideal A) (d : A) :=
  (I.map (algebraMap A (Localization.Away d))).IsRadical

omit [CommRing S] [Algebra S A] [SMulCommClass R S A] in
theorem RadicalOff.clear {I : Ideal A} {d f : A}
    (h : RadicalOff I d) (hf : f ∈ I.radical) : ∃ n : ℕ, d ^ n * f ∈ I := by
  have hm := Ideal.mem_map_of_mem (algebraMap A (Localization.Away d)) hf
  rw [IsLocalization.map_radical (Submonoid.powers d),h.radical] at hm
  obtain ⟨a,ha,he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers d) (Localization.Away d) I f).mp hm
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp ha
  exact ⟨n,he⟩

theorem local_power (ho : Function.Surjective p) (hi : I ≤ Module.annihilator R M)
    (hr : J.map (algebraMap S A) ≤ (I.map (algebraMap R A)).radical)
    {d : S} (hd : RadicalOff (I.map (algebraMap R A)) (algebraMap S A d))
    {z : N} (hz : z ∈ multiple N J) : ∃ n : ℕ, d ^ n • z = 0 := by
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro s hs x _
    obtain ⟨n,hn⟩ := hd.clear (hr (Ideal.mem_map_of_mem _ hs))
    refine ⟨n,?_⟩
    rw [← mul_smul]
    exact Module.mem_annihilator.mp (killed_on_image ho hi (by rw [map_mul,map_pow]; exact hn)) x
  · intro x y hx hy
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,?_⟩
    rw [smul_add,pow_add,mul_smul _ _ y,mul_comm,mul_smul,ha,hb,smul_zero,smul_zero,zero_add]

section Open

variable {W E : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module (Poly W) E]
  {x : Module.End ℂ W} {d : Poly W} {J : Ideal (Poly W)}

theorem higher_support (hd : ev x d ≠ 0)
    (h : ∀ z ∈ multiple E J, ∃ n : ℕ, d ^ n • z = 0) (i : ℕ) :
    point x ∉ Module.support (Poly W) (power E J (i+1)) := by
  intro hm
  obtain ⟨z,hz⟩ := Module.mem_support_iff_exists_annihilator.mp hm
  have hs : z.val ∈ multiple E J := by
    have hh := z.prop
    have hl : power E J (i+1) ≤ multiple E J := by
      rw [power_succ]
      exact Submodule.smul_le.mpr fun _ hc _ _ ↦ Submodule.smul_mem_smul hc Submodule.mem_top
    exact hl hh
  obtain ⟨n,hn⟩ := h z.val hs
  have he : ev x (d^n) = 0 := RingHom.mem_ker.mp (hz
    ((Submodule.mem_annihilator_span_singleton z _).mpr (Subtype.ext hn)))
  rw [map_pow] at he
  exact pow_ne_zero n hd he

variable [Module ℂ E] [IsScalarTower ℂ (Poly W) E]
  [Algebra (Poly W) A] [SMulCommClass R (Poly W) A] {p : A ⊗[R] M →ₗ[Poly W] E}

theorem higher_fibre (ho : Function.Surjective p) (hi : I ≤ Module.annihilator R M)
    (hr : J.map (algebraMap (Poly W) A) ≤ (I.map (algebraMap R A)).radical)
    (hd : RadicalOff (I.map (algebraMap R A)) (algebraMap (Poly W) A d))
    (hv : ev x d ≠ 0) (hj : J ≤ (point x).asIdeal) (i : ℕ) :
    Subsingleton (Fibre (Layer E J (i+1)) x) := by
  have ht : Subsingleton (Fibre (power E J (i+1)) x) := by
    let U := power E J (i+1)
    have hz (z : Fibre U x) : z = 0 := by
      obtain ⟨v,rfl⟩ := (multiple U (point x).asIdeal).mkQ_surjective z
      have hl : power E J (i+1) ≤ multiple E J := by
        rw [power_succ]
        exact Submodule.smul_le.mpr fun _ hc _ _ ↦ Submodule.smul_mem_smul hc Submodule.mem_top
      obtain ⟨n,hn⟩ := local_power ho hi hr hd (hl v.prop)
      have he : d ^ n • v = 0 := Subtype.ext hn
      have he' := congrArg (multiple U (point x).asIdeal).mkQ he
      rw [map_smul,map_zero,scalar_fibre,map_pow] at he'
      exact (smul_eq_zero.mp he').resolve_left (pow_ne_zero _ hv)
    exact ⟨fun z w ↦ (hz z).trans (hz w).symm⟩
  exact (layerFibre E hj (i+1)).injective.subsingleton

end Open

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre

import CombUnipotent.Theory.WavefrontGermTrace

/-! # The trace error is negligible in every normalized leading degree -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

variable {p : CharacterSpace.Parabolic L G} {A : Tests C p.source} {B : Tests C p.target}
    {hp : Isotropic C P} {ν : Measure (Vertical C P)} {b : ℕ}
variable (W : Coordinates hp ν p A B) (H : Haar ν b)
    {φ ψ : SchwartzMap (Chart V) ℂ} {π : Action L}

include H in
theorem Coordinates.negligible (e : Related hp ν φ ψ)
    (hπ : Regular p.source π (Function.support W.J)) (r : ℕ) :
    Tendsto (fun t : ℝ ↦ ((t : ℂ)^r)⁻¹ *
      p.source.trace π (difference p A B b φ ψ t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := hπ.estimate
  obtain ⟨K,hK,hk⟩ := W.uniform H e (r+1)
  have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun t : ℝ ↦ K*M*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.const_mul (K*M)
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds zero_lt_one)]
    with t (ht : 0 < t) ht'
  obtain ⟨hs,hf⟩ := hk t ht (le_of_lt ht')
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
  apply (mul_le_mul_of_nonneg_left (hm _ hs _ hf) (by positivity)).trans
  rw [inv_mul_le_iff₀ (pow_pos ht _),pow_succ]
  exact le_of_eq (by ring)

end BMSZ.Theory.WavefrontRow.Incidence.Germs

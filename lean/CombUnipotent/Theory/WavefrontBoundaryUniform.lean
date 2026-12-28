import CombUnipotent.Theory.WavefrontBoundaryRatio

/-! # A contracting neighborhood from a continuous Jacobian correction -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {z : RealClasses C zs} (p : KKSChart z) {U B : Set (Chart V)}
    {f : Chart V → Chart V} {c : ℝ≥0∞}

theorem kirillov_small_near (z : RealClasses C zs) {x : Chart V} {J : Chart V → ℝ}
    {m : ℕ} {t : ℝ} (ht₀ : 0 < t) (ht : t < 1)
    (hu : IsOpen U) (hx : x ∈ U) (hi : Set.InjOn f U)
    (ho : ∀ y ∈ U, f y ∈ stratum z ↔ y ∈ stratum z)
    (hJ : ContinuousOn J U) (hj : t ^ m * J x = 1)
    (hr : ∀ y ∈ U, y ∈ stratum z → m < orbitRank C y)
    (hd : ∀ p : KKSChart z, ∀ y ∈ p.window U,
      ParamDensity C (modelBasis p.dim) (f ∘ p.coord) y
        (t ^ p.dim * J (p.coord y) * p.weight y)) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ ∃ c : ℝ≥0∞, c < 1 ∧
      ∀ K ⊆ W, IsCompact K → kirillovMeasure z (f '' K) ≤ c * kirillovMeasure z K := by
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  have hc : ContinuousAt (fun y ↦ t ^ (m+1) * J y) x :=
    continuousAt_const.mul (hJ.continuousAt (hu.mem_nhds hx))
  have he : t ^ (m+1) * J x < b := by rw [pow_succ',mul_assoc,hj,mul_one];exact hb
  obtain ⟨W,hw,hW,hw'⟩ := mem_nhds_iff.mp (inter_mem (hu.mem_nhds hx)
    (hc.eventually (gt_mem_nhds he)))
  have hs : W ⊆ U := fun _ h ↦ (hw h).1
  refine ⟨W,hW.mem_nhds hw',hs,ENNReal.ofReal b,ENNReal.ofReal_lt_one.mpr hb',?_⟩
  intro K hK hK'
  apply kirillov_transfer z hW (hi.mono hs) (fun y hy ↦ ho y (hs hy)) _ hK'.measurableSet hK
  intro p
  exact p.bound_of_ratio ht₀ ht (hJ.mono hs) (fun _ h ↦ le_of_lt (hw h).2)
    (fun y hy ↦ hr y (hs hy)) (fun y hy ↦ hd p y (p.window_mono hs hy))

end BMSZ.Theory.WavefrontRow.Incidence.Germs

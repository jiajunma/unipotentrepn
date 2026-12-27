import CombUnipotent.Analysis.SphericalRootsSlices

/-! # Independent triangular decomposition before any simple-root calculation -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent Topology Filter
open scoped Pointwise

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}
  {V : Realization A T} {J : Subgroup G}

namespace Adapted

abbrev Partial (R : Signature) (m : ℕ) := R.Positive ⊕ Fin m → ℝ

def pad (R : Signature) (m : ℕ) : Partial R m →L[ℝ] Angular R m :=
  ContinuousLinearMap.pi fun i ↦ match i with
  | .inl (.inl _) => 0
  | .inl (.inr a) => ContinuousLinearMap.proj (.inl a)
  | .inr i => ContinuousLinearMap.proj (.inr i)

abbrev HalfDomain (R : Signature) (m n : ℕ) := (Coord n × Coord R.rank) × Partial R m

variable (P : Adapted V J) (U : RootPath V o)

def three : Probe T (HalfDomain R m n) :=
  let a := ContinuousLinearMap.fst ℝ (Coord n × Coord R.rank) (Partial R m)
  let b := ContinuousLinearMap.snd ℝ (Coord n × Coord R.rank) (Partial R m)
  let p := U.path.param ((ContinuousLinearMap.fst ℝ _ _).comp a)
  let q := P.line.param ((ContinuousLinearMap.snd ℝ _ _).comp a)
  (p.mul q).mul (P.angular.param ((pad R m).comp b))

omit [IsTopologicalGroup G] in
theorem three_add (x : HalfDomain R m n) :
    (P.three U).tangent x = U.path.tangent x.1.1 + Polar.Tangent.axis R m x.1.2 +
        right R m (pad R m x.2) := by
  simp only [three,Probe.tangent_mul,Probe.tangent_param,P.angular_tangent,P.line_tangent]
  rfl

theorem three_rank : Function.Injective (P.three U).tangent := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  rw [P.three_add] at h
  have hc : x.2 = 0 := by
    ext i
    rcases i with i|i
    · simpa [U.tangential,right,pad,Polar.Tangent.axis] using congrFun h (.inl (.inl (.inl i)))
    · simpa [U.no_center,right,pad,Polar.Tangent.axis] using congrFun h (.inl (.inr i))
  rw [hc,map_zero,map_zero,add_zero] at h
  have ht : x.1.2 = 0 := by
    ext i
    simpa [U.no_radial,Polar.Tangent.axis] using congrFun h (.inr i)
  rw [ht,map_zero,add_zero] at h
  have hu : x.1.1 = 0 := by
    apply U.basis.injective
    ext i
    rw [map_zero,← U.frame]
    exact congrFun h (.inl (.inl (.inr (o i))))
  exact Prod.ext (Prod.ext hu ht) hc

theorem three_open :
    Filter.map (Probe.chart T ∘ (P.three U).f) (𝓝 0) = 𝓝 0 := by
  have he : Fintype.card R.Positive = n := by rw [← Fintype.card_congr o,Fintype.card_fin]
  have hd : Module.finrank ℝ (HalfDomain R m n) = Module.finrank ℝ (Space R m) := by
    simp only [HalfDomain,Space,Partial,Coord,Axes,Module.finrank_prod,
      Module.finrank_pi,Fintype.card_sum,Fintype.card_fin,he]
    omega
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (P.three U).tangent.toLinearMap) hd).mp (P.three_rank U)
  rw [(P.three U).chart_derivative.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)]
  simp [Probe.zero,Probe.chart,T.chart_one]

include P U in
theorem near_product (hk : ∀ g : G, V.proj g ∈ K → g ∈ J) :
    (A.B : Set G) * (J : Set G) ∈ 𝓝 (1:G) := by
  obtain ⟨W,ho,h1,hi⟩ := T.chart_inj
  have ht : Tendsto (fun g : G ↦ Probe.chart T (V.proj g)) (𝓝 1) (𝓝 0) := by
    have hv := (T.chart_cont.comp V.continuous).tendsto 1
    simpa [Probe.chart,map_one,T.chart_one] using hv.const_smul ((2:ℝ)⁻¹)
  have hv : V.proj ⁻¹' W ∈ 𝓝 (1 : G) :=
    (ho.preimage V.continuous).mem_nhds (by simpa using h1)
  have hw : (P.three U).f ⁻¹' W ∈ 𝓝 0 :=
    (ho.preimage (P.three U).cont).mem_nhds (by simpa only [Set.mem_preimage,Probe.zero] using h1)
  have ha : (Probe.chart T ∘ (P.three U).f) '' ((P.three U).f ⁻¹' W) ∈ 𝓝 0 := by
    rw [← P.three_open U]
    exact Filter.image_mem_map hw
  refine mem_of_superset (inter_mem hv (ht ha)) ?_
  rintro g ⟨hg,x,hx,he⟩
  have hm : (P.three U).f x = V.proj g := hi hx hg (smul_right_injective _ (by norm_num :
    (2:ℝ)⁻¹ ≠ 0) he)
  let b := U.u x.1.1 * A.a x.1.2
  have hz : V.proj (b⁻¹*g) = P.angular.f (pad R m x.2) := by
    rw [map_mul,map_inv,inv_mul_eq_iff_eq_mul,← hm]
    unfold b
    rw [map_mul]
    rfl
  exact Set.mem_mul.mpr ⟨_,A.prod_mem (U.observable.germ.mem _) _,b⁻¹*g,
    hk _ (by rw [hz]; exact (P.arc.f _).property),mul_inv_cancel_left _ _⟩

variable [T2Space G] [SecondCountableTopology G] [CompactSpace J]

def product (h : Monotone (w o (height R))) (hk : ∀ g : G, V.proj g ∈ K → g ∈ J)
    (hm : Meets J) : ANCoordinates A.B J := by
  have ho := open_BK (P.near_product U hk)
  have hc := (U.chart h).closed.mul_right_of_isCompact
    (show IsCompact (J : Set G) from isCompact_iff_compactSpace.mpr inferInstance)
  have hfull : (A.B : Set G) * (J : Set G) = Set.univ := by
    by_contra h'
    obtain ⟨k,hk'⟩ := hm _ (show IsClopen ((A.B : Set G) * (J : Set G))ᶜ from
      (show IsClopen _ from ⟨hc,ho⟩).compl) (Set.nonempty_compl.mpr h')
    exact hk' (Set.mem_mul.mpr ⟨1,A.B.one_mem,k,k.property,one_mul _⟩)
  exact (U.chart h).iwasawa (by rw [hfull]; exact dense_univ)

end Adapted
end BMSZ.Analysis.Positive.ClassicalRoots

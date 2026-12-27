import CombUnipotent.Analysis.SphericalRootsCenterLift

/-! # A neighborhood of the identity lies in the opposite cell -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Adapted
open RootDensity Real Polar Polar.Tangent Topology Filter
open scoped Pointwise

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}
  {V : Realization A T} {J : Subgroup G}
  (P : Adapted V J) (U : RootPath V o) (h : Monotone (w o (height R)))
  (u : J) (hu : ∀ s : ℝ, A.a (s • height R) * (u : G) = (u : G) * A.a (-(s • height R)))

def good (W : Set H) (x : Domain R m n) : Prop :=
  (P.cycle U u).f x ∈ W ∧
  ∀ g : G, V.proj g = P.angular.f x.2.2 → P.angular.f x.2.2 ∈ K →
    select m o (Probe.chart T (P.angular.f x.2.2)) = 0 →
      ∀ s : ℝ, Commute (A.a (s • height R)) g

omit [IsTopologicalGroup G] in
include V in
theorem target_cont : Continuous (fun g : G ↦
    (Probe.chart T (V.proj g),0,0) : G → Range R m n) :=
  ((show Continuous (fun _ : G ↦ (2:ℝ)⁻¹) from continuous_const).smul
    (T.chart_cont.comp V.continuous)).prodMk (continuous_const.prodMk continuous_const)

theorem good_nhds {W : Set H} (hw : W ∈ 𝓝 (1 : H)) : {x | P.good U u W x} ∈ 𝓝 0 := by
  have ht : Tendsto (P.cycle U u).f (𝓝 0) (𝓝 1) := by
    simpa only [Probe.zero] using (P.cycle U u).cont.tendsto 0
  have hk : Tendsto (P.compactPath n).f (𝓝 0) (𝓝 1) := by
    simpa only [Probe.zero] using (P.compactPath n).cont.tendsto 0
  exact ((ht.eventually (eventually_mem_set.mpr hw)).and
    (hk.eventually (FrameCenter.near (o := o) V)))

include hu in
theorem image {W : Set H} (hw : W ∈ 𝓝 (1 : H)) :
    P.total U u '' {x | P.good U u W x} ∈ 𝓝 0 := by
  rw [← P.open_at U hu]
  exact Filter.image_mem_map (P.good_nhds U u hw)

variable [T2Space G]

theorem interior (hk : ∀ g : G, V.proj g ∈ K → g ∈ J) :
    cell A.B (P.opposite U h u hu).L ∈ 𝓝 (1 : G) := by
  obtain ⟨W,ho,h1,hi⟩ := T.chart_inj
  have ht : Tendsto (fun g : G ↦ (Probe.chart T (V.proj g),0,0) : G → Range R m n)
      (𝓝 1) (𝓝 0) := by
    simpa only [map_one,Probe.chart,T.chart_one,smul_zero,Prod.mk_zero_zero] using
      (target_cont (n := n) (V := V)).tendsto 1
  have hv : V.proj ⁻¹' W ∈ 𝓝 (1 : G) :=
    (ho.preimage V.continuous).mem_nhds (by simpa using h1)
  refine mem_of_superset (inter_mem hv (ht (P.image U u hu (ho.mem_nhds h1)))) ?_
  rintro g ⟨hg,x,⟨hx,hs⟩,he⟩
  have hy : Probe.chart T ((P.cycle U u).f x) = Probe.chart T (V.proj g) := congrArg Prod.fst he
  have hm : (P.cycle U u).f x = V.proj g := hi hx hg
    (funext fun i ↦ mul_left_cancel₀ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) (congrFun hy i))
  let b := U.u x.1.1 * A.a x.1.2
  let q := (u:G) * U.u x.2.1 * (u:G)⁻¹
  let z := (b*q)⁻¹ * g
  have hz : V.proj z = P.angular.f x.2.2 := by
    unfold z b q
    rw [map_mul,map_inv,inv_mul_eq_iff_eq_mul,← hm,P.cycle_val,map_mul,map_mul,map_mul,
      map_mul,map_inv]
  have hk' : P.angular.f x.2.2 ∈ K := (P.arc.f _).property
  have hM : z ∈ compactPart (U.chart h) J :=
    (U.observable.germ.compact_iff h z).mpr
      ⟨hk z (hz.symm ▸ hk'), hs z hz hk' (congrArg (fun c ↦ c.2.1) he)⟩
  have hb : b ∈ A.B := A.prod_mem (U.observable.germ.mem _) _
  have hq : q ∈ negative (U.chart h) u := by
    apply (negative_iff _ _ _).mpr
    refine ⟨x.2.1,?_⟩
    change (u:G) * (U.u x.2.1 * A.a 0) * (u:G)⁻¹ = q
    rw [A.zero,mul_one]
  rw [Weyl.big]
  exact Set.mem_mul.mpr ⟨_,Set.mem_mul.mpr ⟨b,hb,q,hq,rfl⟩,z,hM,mul_inv_cancel_left _ _⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Adapted

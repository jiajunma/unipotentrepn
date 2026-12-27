import CombUnipotent.Analysis.CartanPatchTransfer

/-!
# Radial integration from one transverse patch

The analytic inputs concern only the derivatives along this patch.
It may be arbitrarily small inside one regular angular orbit.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed.Patch

open RootDensity Real ClassicalSpace Set MeasureTheory
open scoped ENNReal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X]
  {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (A : H.Patch M X)


structure Data (B : Type*) [NormedRing B] [NormedAlgebra ℝ B] where
  m : ℕ
  factors : Factors R m A.domain A.param B
  measurable : Measurable A.p
  continuous : Continuous factors.A
  regular : ∀ x ∈ A.U, (factors.A x).det ≠ 0
  singular : DifferentiableOn ℝ (factors.ρ ∘ A.param) A.singular

variable {A} (D : Data A B) (hf : R.Fits C) (hn : M.Native)

section Local
variable [SecondCountableTopology G]

def geometry : Geometry R (M.coord R hf) X B := by
  have : SecondCountableTopology M.compact := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hm : Measurable A.param := (turn_cont M).measurable.comp
    ((D.measurable.comp measurable_fst).prodMk ((H.continuous M hn).measurable.comp measurable_snd))
  exact { S := A.sectionData hf hn hm
          m := D.m
          F := D.factors
          singular := D.singular
          region := ordered R
          angles := A.U
          subset := ordered_subset R
          meas := (ordered_closed R).measurableSet
          angleMeas := A.op.measurableSet
          compact := A.compact
          angular := D.continuous
          nonsingular := D.regular
          domain := rfl
          nonempty := A.ne.prod (regular_nonempty R)
          seams := ⟨∅,measure_empty,fun _ hx ↦ .inr ⟨mem_univ _,hx.2.2⟩⟩
          coord := fun _ hx ↦ A.coord hf hx.2.1 }

variable [FiniteDimensional ℝ X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    [FiniteDimensional ℝ B] [LocallyCompactSpace G] (dg : Measure G) [dg.IsHaarMeasure]

include D hn in
theorem integration :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Coord R.rank → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      (∫⁻ g, ENNReal.ofReal (f (M.coord R hf g)) ∂dg) =
        ∫⁻ x, ENNReal.ofReal (f x * R.restricted (ordered R) C x) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (X × Coord R.rank)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have : dg.IsMulRightInvariant := H.biinvariant hf hn dg
  have : dg.IsInvInvariant := Positive.ClassicalRoots.inversion dg
  let Q := geometry D hf hn
  let K := Q.kak
  have ho : IsOpen (K.P.F '' K.P.D) := Q.S.tgt
  have he : K.P.D.Nonempty := Q.nonempty
  obtain ⟨c,hc,hf',h⟩ := K.P.local_haar volume K.H.weight dg K.pos
    (ho.measure_pos dg (he.image K.P.F)) K.weight_meas K.weight_pos K.H.transition
  have hz := K.P.singular volume K.H.weight dg K.null ho he h
  obtain ⟨d,hd,hd',ht⟩ := A.transfer hf hn dg hz
  let b := d * c * K.angular
  have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero hd hc) K.angular_pos.ne'
  have hb' : b ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hd' hf') K.angular_finite
  refine ⟨b.toReal, ENNReal.toReal_pos hb hb', ?_⟩
  intro f hm hp
  rw [ht _ hm.ennreal_ofReal]
  change d * (∫⁻ g in K.P.F '' K.P.D, ENNReal.ofReal (f (M.coord R hf g)) ∂dg) =
    ∫⁻ x, ENNReal.ofReal (f x * R.restricted K.region b.toReal x)
  rw [h,lintegral_smul_measure,smul_eq_mul,K.radial (hn.continuous_coord R hf).measurable f hm,
    ← mul_assoc,← mul_assoc]
  let u (x : Coord R.rank) :=
    ENNReal.ofReal (R.rootProd sinh x) * ENNReal.ofReal (f x)
  have hu : Measurable u := (root_cont R).measurable.ennreal_ofReal.mul hm.ennreal_ofReal
  rw [← lintegral_const_mul b hu, ← lintegral_indicator K.meas]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ K.region
  · rw [indicator_of_mem hx,Signature.restricted,indicator_of_mem hx,ENNReal.ofReal_mul (hp x),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hb']
    simp only [u]
    ac_rfl
  · rw [indicator_of_notMem hx,Signature.restricted,indicator_of_notMem hx,mul_zero,
      ENNReal.ofReal_zero]


end Local

variable [FiniteDimensional ℝ X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    [FiniteDimensional ℝ B]

def haar (dg : Measure G) [dg.IsHaarMeasure] : Symplectic.Formula R (M.coord R hf) dg := by
  let I := Fin (Module.finrank ℂ V)
  have : SecondCountableTopology (Matrix I I ℂ) := by
    change SecondCountableTopology (I → I → ℂ)
    infer_instance
  have : LocallyCompactSpace (Matrix I I ℂ) := by
    change LocallyCompactSpace (I → I → ℂ)
    infer_instance
  have : SecondCountableTopology G := hn.secondCountableTopology
  have : LocallyCompactSpace G := hn.embedding.locallyCompactSpace
  exact { region := ordered R
          subset := ordered_subset R
          meas := (ordered_closed R).measurableSet
          b := (integration D hf hn dg).choose
          pos := (integration D hf hn dg).choose_spec.1
          integral := (integration D hf hn dg).choose_spec.2 }

end BMSZ.Analysis.Polar.Seed.Patch

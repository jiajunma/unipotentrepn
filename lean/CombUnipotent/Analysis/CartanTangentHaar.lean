import CombUnipotent.Analysis.CartanTangentFactors

/-! # Radial formula from two compact paths normalized at the identity -/

noncomputable section
namespace BMSZ.Analysis.Polar.Tangent
open RootDensity Matrix Set

variable {R : Signature} {m : ℕ} {G B : Type*} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {K : Subgroup G}

namespace Frame

open MeasureTheory ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {H : Seed C R}
  {M : C.MatrixModel G} [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {T : Frame R m M.compact B} (L : Arc T (left R m)) (D : Arc T (right R m))
  (ha : Radial T (H.radial M))

def turnPair (x : Angular R m) : M.compact × M.compact := ((L.f x)⁻¹,D.f x)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ B] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
theorem factor (x : Angular R m × Coord R.rank) :
    H.product M (turnPair L D) x = (L.f x.1:G) * H.radial M x.2 * D.f x.1 := by
  simp [Seed.product,turnPair,Seed.turn]

def origin [SecondCountableTopology G] [CompactSpace M.compact] :
    H.Origin M (Angular R m) B := by
  have : SecondCountableTopology M.compact := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hp : Continuous (turnPair L D) := L.cont.inv.prodMk D.cont
  let v := (regular_nonempty R).some
  let F := factors L D ha (factor L D)
  refine {
    p := turnPair L D
    measurable := hp.measurable
    Ω := univ
    op := isOpen_univ
    cont := hp.continuousOn
    o := 0
    ho := mem_univ _
    v := v
    hv := (regular_nonempty R).some_mem
    m := m
    F := F
    angular := A_cont L D
    regular := ?_
    matrix := T.continuous
    faithful := T.faithful
    span := T.span
    smooth := ?_ }
  · change (A L D 0).det ≠ 0
    rw [A_zero,det_one]
    exact one_ne_zero
  rw [F.factor]
  exact (((L.smooth.comp contDiff_fst).mul
    (ha.smooth.comp contDiff_snd)).mul (D.smooth.comp contDiff_fst)).contDiffAt

def haar (hf : R.Fits C) (hn : M.Native) (dg : Measure G) [dg.IsHaarMeasure] :
    Symplectic.Formula R (M.coord R hf) dg := by
  let I := Fin (Module.finrank ℂ V)
  have : SecondCountableTopology (Matrix I I ℂ) := by
    change SecondCountableTopology (I → I → ℂ)
    infer_instance
  have : SecondCountableTopology G := hn.secondCountableTopology
  have : CompactSpace M.compact := isCompact_iff_compactSpace.mp (hn.compact R hf)
  exact (origin L D ha).haar hf hn dg

end Frame
end BMSZ.Analysis.Polar.Tangent

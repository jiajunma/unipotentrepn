import CombUnipotent.Analysis.SphericalRootsWord

/-! # From geometric open-cell coordinates to the compact integral -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory MeasureTheory.Measure Topology Bruhat

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B] [CompactSpace M]
  {C : Triangular.Chart B (w o)} {D : ANCoordinates B K} {O : Opposite C K M L}
  {dg : Measure G}

/-- Factorization of the opposite nilradical in normalized root coordinates.
The permutation matches the order of the rank-one factors with the order
chosen in the triangular chart. -/
structure WordData (D : ANCoordinates B K) (O : Opposite C K M L) where
  roots : List (Root (seed o D C))
  regular : Bruhat.regular (half R) roots
  perm : Fin (Word.dim roots) ≃ Fin n
  relation : ∀ x, Word.eval roots x * (O.longest : G)⁻¹ =
    O.element (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) perm x)

namespace Opposite
variable (O : Opposite C K M L)

def endpoint (m : M) := (O.longest : G)⁻¹ * (m : G)⁻¹

omit [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    [LocallyCompactSpace B] [CompactSpace M] in
theorem endpoint_cont : Continuous O.endpoint := continuous_const.mul continuous_subtypeVal.inv

def terminal (dm : Measure M) := dm.map O.endpoint

instance (dm : Measure M) [IsProbabilityMeasure dm] : IsProbabilityMeasure (O.terminal dm) where
  measure_univ := by rw [terminal,Measure.map_apply O.endpoint_cont.measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

omit [SecondCountableTopology G] [LocallyCompactSpace B] [CompactSpace M] in
theorem terminal_compact [CompactSpace K] (dm : Measure M) :
    ∀ᵐ x ∂O.terminal dm, x ∈ K := by
  have hm : MeasurableSet (K : Set G) := (isCompact_iff_compactSpace.mpr inferInstance).measurableSet
  apply (ae_map_iff O.endpoint_cont.measurable.aemeasurable hm).mpr
  exact ae_of_all _ fun m ↦ K.mul_mem (K.inv_mem O.longest.property) (K.inv_mem (O.compact m.property))

end Opposite

namespace WordData
variable (W : WordData D O)

omit [CompactSpace M] in
theorem product (dm : Measure M) [IsProbabilityMeasure dm] :
    chain (O.terminal dm) W.roots = O.law dm := by
  have : SecondCountableTopology M := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hp := (MeasurePreserving.id dm).prod
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) W.perm)
  have hc : Continuous O.element :=
    (continuous_const.mul (continuous_subtypeVal.comp
      (C.split.continuous.comp (continuous_const.prodMk continuous_id')))).mul continuous_const
  have hm : Measurable (fun p : M × Coord n ↦ O.element p.2 * (p.1 : G)⁻¹) :=
    ((hc.comp continuous_snd).mul (continuous_subtypeVal.comp continuous_fst).inv).measurable
  rw [Opposite.terminal,Word.chain_eq _ _ O.endpoint_cont.measurable,O.law_eq,
    ← hp.map_eq,Measure.map_map hm hp.measurable]
  apply congrArg (fun f ↦ Measure.map f _)
  ext1 p
  change Word.eval W.roots p.2 * ((O.longest : G)⁻¹ * (p.1 : G)⁻¹) = _
  rw [← mul_assoc,W.relation]
  rfl

end WordData

/-- Geometric data of the conull open cell. No Haar density or principal
minor occurs in the fields. -/
structure OpenCoordinates (D : ANCoordinates B K) (O : Opposite C K M L) (dg : Measure G)
    extends WordData D O where
  embedding : IsOpenEmbedding (Orbit.coordinate B L.subtype)
  full : ∀ᵐ g ∂dg, g ∈ Set.range (Orbit.coordinate B L.subtype)

namespace OpenCoordinates
variable (P : OpenCoordinates D O dg) (A : Model C K z)
  [CompactSpace K] [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (dm : Measure M) [dm.IsHaarMeasure] [IsProbabilityMeasure dm]

def cell : Bruhat.Cell D A.adjoint (Coord R.rank) dg C.db where
  positive := A.positive
  seed := seed o D C
  roots := P.roots
  reduced := P.regular
  terminal := O.terminal dm
  probability := inferInstance
  compact := O.terminal_compact dm
  haar := by
    rw [P.product]
    exact O.open_haar dm dg C.db P.embedding P.full
  cell := {x | A.adjoint.flag x}
  support := by
    rw [P.product]
    exact O.flag dm P.embedding A
  stable := A.flag_stable
  minor _ h := h

end OpenCoordinates
end BMSZ.Analysis.Positive.ClassicalRoots

import CombUnipotent.Theory.InducedUnitaryNormalized

/-! # From normalized smooth sections to the models of Theorem 2.3 -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

variable {G H L : Type} [Group G] [Group H] [Group L] [TopologicalSpace L]
  {X : Action G} {Y : Action H} {Z : Action L} {Q K : Subgroup L}
  [MeasurableSpace K] {dk : Measure K} {D : Decomposition Q dk}

namespace Sections

section Cover
variable {N : Subgroup G} [N.Normal] {hn : N ≤ X.act.ker}

/-- Lift the Levi coordinate through a central quotient. All lifts act
identically, so no continuous section of the covering map is involved. -/
def cover (S : Sections D (descend X N hn) Z) : Sections D X Z where
  realize := S.realize
  faithful := S.faithful
  levi q := Classical.choose (QuotientGroup.mk_surjective (S.levi q))
  covariance q a x := by
    have eq := S.covariance q a x
    have hl := Classical.choose_spec (QuotientGroup.mk_surjective (S.levi q))
    rw [← hl] at eq
    exact eq
  translate := S.translate

theorem cover_apply (S : Sections D (descend X N hn) Z) (z : Z.V) (g : L) :
    S.cover.realize z g = S.realize z g := rfl

end Cover

variable [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasureOnCompacts dk]
  [dk.IsOpenPosMeasure]

/-- The smooth section model supplies the compact realization used at the
packet level. It suffices to prescribe a dense set of values at the identity. -/
theorem normalized (S : Sections D (tensor X Y) Z)
    (hd : DenseRange (fun z ↦ S.realize z 1)) : Normalized X Y Z :=
  ⟨{ K := K, dk := dk, picture := S.picture, point := 1, dense := hd }⟩

theorem normalized_of_surjective (S : Sections D (tensor X Y) Z)
    (he : Function.Surjective (fun z ↦ S.realize z 1)) : Normalized X Y Z :=
  S.normalized he.denseRange

theorem normalized_quotient {N : Subgroup (G × H)} [N.Normal] {hn : N ≤ (tensor X Y).act.ker}
    (S : Sections D (descend (tensor X Y) N hn) Z)
    (hd : DenseRange (fun z ↦ S.realize z 1)) : Normalized X Y Z :=
  S.cover.normalized hd

/-- An independent route when simplicity of the external tensor is available.
This argument needs neither density of evaluation nor simplicity of the target. -/
theorem induce_of_simple_tensor (S : Sections D (tensor X Y) Z)
    (hx : UnitaryLift.Unitarizable X) (hy : UnitaryLift.Unitarizable Y)
    (hs : (tensor X Y).Simple) : UnitaryLift.Unitarizable Z :=
  S.unitarizable (tensor_unitarizable hx hy hs)

theorem induce_quotient_of_simple_tensor {N : Subgroup (G × H)} [N.Normal]
    {hn : N ≤ (tensor X Y).act.ker} (S : Sections D (descend (tensor X Y) N hn) Z)
    (hx : UnitaryLift.Unitarizable X) (hy : UnitaryLift.Unitarizable Y)
    (hs : (descend (tensor X Y) N hn).Simple) : UnitaryLift.Unitarizable Z :=
  S.cover.induce_of_simple_tensor hx hy ((descend_simple hn).mp hs)

end Sections

end BMSZ.Theory.InducedUnitary

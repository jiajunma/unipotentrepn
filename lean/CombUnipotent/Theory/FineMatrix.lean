import CombUnipotent.Theory.FineMatrixModel

/-! # The compact fine models for the actual special and metaplectic covers -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

open TypeA Analysis.SectionTen.InductionStep
open FineExterior (Compact Regular)
namespace Native

/-- Use the normalized Haar measure of the analytic part. The
regularity input is common to all objects of the CW category. -/
def compactData {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {A : CharacterSpace G}
    (K : Subgroup G) [CompactSpace K] (h : ∀ Z ∈ A.cw, Regular K.subtype Z) :
    Compact A K.subtype where
  dk := Analysis.Positive.ClassicalRoots.probability K
  reg := h

private theorem subgroup_count {G : Type} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (K : Subgroup G) : SecondCountableTopology K :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

attribute [local instance] ClassicalGroup.count restricted_compact subgroup_count

variable {n r : ℕ} {b : DualPart} {hb : b.SortedGE}
    (S : ClassicalGroup) (e : Fin n ≃ Slots b) (p : AR (diagram b hb))

section Orthogonal
variable {A : CharacterSpace (special S)} {X : Action (special S)}
    (h : S.sig.kind = .B ∨ S.sig.kind = .D)
    (hp : S.sig.p = n) (hq : S.sig.q = n+r)
    (B : Compact A (restricted S).compact.subtype)

/-- Ordinary case in Counting (6.19). Both the intersection and its
orthogonal projection are computed, also for the disconnected compact. -/
theorem special_model
    (Z : Sections (restricted S).compact
      ((restricted S).parabolic (orthogonal S h hp hq) e)
      ((restricted S).signs (orthogonal S h hp hq) e p) X) :
    FineExterior.Model X
      ((restricted S).ordinaryFamily (orthogonal S h hp hq) (restricted_coefficients S) B) :=
  Model.ordinary p (restricted_coefficients S) B Z

end Orthogonal

section Cover
variable {A : CharacterSpace S.G} {X : Action S.G}
    (hm : S.sig.kind = .M) (hp : S.sig.p = n) (hq : S.sig.q = n)
    (d : S.CoverData) (B : Compact A (full S).compact.subtype)

private theorem compact_full (S : ClassicalGroup) : CompactSpace (full S).compact :=
  S.native.compact

attribute [local instance] compact_full

/-- Metaplectic case in Counting (6.19). The compact square root and
the positive grade are taken from the actual cover data. -/
theorem metaplectic_model
    (u : (full S).Lift (symplectic S (.inl hm) hp hq) e (character S d))
    (Z : Sections (full S).compact
      ((full S).parabolic (symplectic S (.inl hm) hp hq) e) (u.signs p) X) :
    FineExterior.Model X ((full S).genuineFamily (symplectic S (.inl hm) hp hq)
      (full_coefficients S) B (character_continuous S d hm)) :=
  Model.genuine p (full_coefficients S) B u (half S d hm hp hq) (character_continuous S d hm) Z

end Cover
end Native

end BMSZ.Theory.FineMatrix

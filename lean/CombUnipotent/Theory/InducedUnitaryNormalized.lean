import CombUnipotent.Theory.InducedUnitarySimple

/-! # Normalized induction from two unitarizable factors to a simple target -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open Analysis (pureTensor CompletedTensor)

variable {G H L : Type} [Group G] [Group H] [Group L]
  {X : Action G} {Y : Action H} {Z : Action L}

section Compact
variable {K : Type*} [TopologicalSpace K]

theorem Restriction.nontrivial (R : Restriction K X Z) (h : Nontrivial Z.V) :
    Nontrivial X.V := by
  obtain ⟨x,hx⟩ := exists_ne (0 : Z.V)
  obtain ⟨t,ht⟩ := not_forall.mp (fun he ↦ hx (R.separates x he))
  exact ⟨R.eval t x,0,ht⟩

theorem Restriction.detects_dense (R : Restriction K X Z) (U : HilbertMap X) {k : K}
    (hd : DenseRange (R.eval k)) {x : X.V} (hx : U.embed x ≠ 0) :
    ∃ z : Z.V, U.embed (R.eval k z) ≠ 0 := by
  by_contra! h
  exact hx (hd.induction_on (p := fun v ↦ U.embed v = 0) x
    (isClosed_eq U.embed.continuous continuous_const) h)

variable [MeasurableSpace K] {dk : Measure K} [CompactSpace K]
  [OpensMeasurableSpace K] [IsFiniteMeasureOnCompacts dk] [dk.IsOpenPosMeasure]

/-- Only the target is assumed simple. Density of evaluation at one
point rules out the zero pullback from the Hilbert tensor product. -/
theorem Picture.induce (P : Picture dk (tensor X Y) Z)
    (hx : UnitaryLift.Unitarizable X) (hy : UnitaryLift.Unitarizable Y)
    (hs : Z.Simple) {k : K} (hd : DenseRange (P.eval k)) :
    UnitaryLift.Unitarizable Z := by
  obtain ⟨U,hu⟩ := hilbert_iff.mp hx
  obtain ⟨V,hv⟩ := hilbert_iff.mp hy
  obtain ⟨x,y,hxy⟩ := nonzero_pure (P.nontrivial hs.1)
  have hx' : U.embed x ≠ 0 := by
    intro he
    apply hxy
    rw [hu (he.trans (map_zero _).symm)]
    simp [pureTensor]
  have hy' : V.embed y ≠ 0 := by
    intro he
    apply hxy
    rw [hv (he.trans (map_zero _).symm)]
    simp [pureTensor]
  obtain ⟨z,hz⟩ := P.detects_dense (U.product V) hd (U.product_pure V hx' hy')
  exact P.unitarizable_of_simple (U.product V) hs hz

end Compact

/-- A compact model on the actual smooth projective tensor. No assertion
of irreducibility, nondegeneracy or unitarity is included. -/
structure Model (X : Action G) (Y : Action H) (Z : Action L) where
  K : Type
  [top : TopologicalSpace K]
  [compact : CompactSpace K]
  [meas : MeasurableSpace K]
  [opens : OpensMeasurableSpace K]
  dk : Measure K
  [finite : IsFiniteMeasureOnCompacts dk]
  [support : dk.IsOpenPosMeasure]
  picture : Picture dk (tensor X Y) Z
  point : K
  dense : DenseRange (picture.eval point)

attribute [instance] Model.top Model.compact Model.meas Model.opens Model.finite Model.support

def Normalized (X : Action G) (Y : Action H) (Z : Action L) : Prop := Nonempty (Model X Y Z)

theorem Normalized.unitarizable (h : Normalized X Y Z)
    (hx : UnitaryLift.Unitarizable X) (hy : UnitaryLift.Unitarizable Y)
    (hs : Z.Simple) : UnitaryLift.Unitarizable Z := by
  obtain ⟨D⟩ := h
  exact D.picture.induce hx hy hs D.dense

end BMSZ.Theory.InducedUnitary

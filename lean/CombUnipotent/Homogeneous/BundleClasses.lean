import CombUnipotent.Homogeneous.BundleExact
import CombUnipotent.Homogeneous.Complex

/-! # The integral Grothendieck group of algebraic bundles on the orbit family -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

variable (q : OrbitFamily U r C)

/-- Generators have a chart atlas on one of the orbits. Relations are
all fibrewise short exact sequences of equivariant bundle maps. -/
def algebraic (U : α → Subgroup G) (r : G → ι → ℂ) (C : ∀ i, CoordAlg ℂ (G ⧸ U i)) :
    Fibres α where
  ι := Bundle U r C
  base := Bundle.base
  fibre := Bundle.space
  sequence := Bundle.Exact
  same := by rintro _ _ _ ⟨f,g,_⟩; exact ⟨f.same,g.same⟩
  exact := by
    rintro E F H ⟨f,g,h⟩
    obtain ⟨hi,hk,hs⟩ := (Bundle.origin_short f g).mp (h _)
    exact ⟨_,_,hi,LinearMap.exact_iff.mpr hk.symm,hs⟩

def restrictBundle : Assignment (algebraic U r C) (Stabilizer.bundles U r) where
  onObj := Bundle.fibre q
  exact := (Bundle.exact_iff q).mp
  base _ := rfl
  rank _ := rfl

def induceBundle : Assignment (Stabilizer.bundles U r) (algebraic U r C) where
  onObj := associatedBundle q
  exact := by
    intro A B D h
    apply (Bundle.exact_iff q).mpr
    rw [associated_fibre q A,associated_fibre q B,associated_fibre q D]
    exact h
  base _ := rfl
  rank _ := rfl

theorem bundle_class_eq (E F : Bundle U r C) (h : E.fibre q = F.fibre q) :
    (algebraic U r C).bundle E = (algebraic U r C).bundle F := by
  let Z : Stabilizer.Entry U r :=
    ⟨E.base,0,1,fun x ↦ ⟨_,Expression.constant x,fun _ ↦ rfl⟩⟩
  have hz : Stabilizer.Exact (E.fibre q) (E.fibre q) Z := by
    refine ⟨rfl,rfl,⟨LinearMap.id,0,Function.injective_id,
      fun y ↦ ⟨0,Subsingleton.elim _ _⟩,?_,fun _ _ ↦ rfl,fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    rw [range_id,ker_zero]
  have ha : Bundle.Exact E E (associatedBundle q Z) :=
    (Bundle.exact_iff q).mpr (by rwa [associated_fibre])
  have hb : Bundle.Exact F E (associatedBundle q Z) :=
    (Bundle.exact_iff q).mpr (by rwa [← h,associated_fibre])
  let P := algebraic U r C
  exact add_right_cancel ((P.bundle_add (i := E) (j := E) (k := associatedBundle q Z)
    ha).symm.trans (P.bundle_add (i := F) (j := E) (k := associatedBundle q Z) hb))

end BMSZ.Homogeneous

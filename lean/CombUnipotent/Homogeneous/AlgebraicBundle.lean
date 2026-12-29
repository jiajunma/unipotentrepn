import CombUnipotent.Homogeneous.BundleIsotropy
import CombUnipotent.Homogeneous.Associated

/-! # The associated algebraic bundle and evaluation at the base point -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

/-- For each orbit, the quotient and the group carry their own coordinate algebras. -/
abbrev OrbitFamily (U : α → Subgroup G) (r : G → ι → ℂ)
    (C : ∀ i, CoordAlg ℂ (G ⧸ U i)) :=
  ∀ i, QuotientCoords (U i) (C i) (symbols r)

/-- A bundle on one orbit of a family, with frames in a principal open cover. -/
structure Bundle (U : α → Subgroup G) (r : G → ι → ℂ) (C : ∀ i, CoordAlg ℂ (G ⧸ U i)) where
  base : α
  n : ℕ
  action : FibreAction (U base) n
  atlas : FibreAtlas (symbols r) (C base) action

variable (q : OrbitFamily U r C)

def Bundle.fibre (E : Bundle U r C) : Stabilizer.Entry U r :=
  ⟨E.base,E.n,E.action.isotropy,
    (stabilizer_polynomial _).mpr (E.atlas.polynomial_isotropy (q E.base))⟩

/-- No assumption about the existence of local sections of the orbit map
is made. Only a frame of covariant polynomial columns is chosen locally. -/
def associatedBundle (A : Stabilizer.Entry U r) : Bundle U r C where
  base := A.base
  n := A.n
  action := inducedAction A.action
  atlas := OpenBasis.atlas (fun y ↦ Classical.choice
    (OpenBasis.exists_at (q A.base) ((stabilizer_polynomial _).mp A.regular) y)) (q A.base)

theorem associated_fibre (A : Stabilizer.Entry U r) :
    (associatedBundle q A).fibre q = A := by
  cases A
  simp only [Bundle.fibre,associatedBundle,induced_isotropy]

/-- Exact reconstruction on the given fibre, including the action of the kernel. -/
theorem associated_action (A : Stabilizer.Entry U r) (u : U A.base) :
    (associatedBundle q A).action.act u.val (origin (U A.base)) = A.action u :=
  induced_origin A.action u

theorem bundle_exists (A : Stabilizer.Entry U r) :
    ∃ E : Bundle U r C, E.fibre q = A := ⟨associatedBundle q A,associated_fibre q A⟩

end BMSZ.Homogeneous

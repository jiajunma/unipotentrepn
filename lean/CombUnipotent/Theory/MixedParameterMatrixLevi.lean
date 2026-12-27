import CombUnipotent.Theory.MixedParameterRemainder

/-! # The surjective homomorphism to the matrix Levi -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module LinearMap ClassicalSpace Orbit.Isotropic
variable {S : Stage} {P : Submodule ℂ S.V} (hp : Isotropic S.space P)
  (g : stabilizer S P)
  {R : Stage} (f : S.sig.kind = R.sig.kind)
  (o : hp.adapted.space.gradingSignature = R.signs)
  {q : Bool} {b : DualPart} (e : q = quaternionic S.sig.kind) (n : finrank ℂ P = b.sum)

def matrixLevi : stabilizer S P →* GLUnitary.Group q b × R.space.realGroup :=
  (linearBlock hp e n).prod (remainder hp f o)

theorem matrix_onto : Function.Surjective (matrixLevi hp f o e n) := by
  rintro ⟨a,y⟩
  obtain ⟨g,hg⟩ := onto hp ((linearCoordinates hp e n).symm a,(remainderCoordinates hp f o).symm y)
  refine ⟨g,Prod.ext ?_ ?_⟩
  · exact (congrArg (linearCoordinates hp e n) (congrArg Prod.fst hg)).trans
      ((linearCoordinates hp e n).apply_symm_apply a)
  · exact (congrArg (remainderCoordinates hp f o) (congrArg Prod.snd hg)).trans
      ((remainderCoordinates hp f o).apply_symm_apply y)

variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs} (u : Position C S s z)

theorem projection_onto : Function.Surjective (projection u) :=
  S.toClassicalGroup.onto.comp u.group.symm.surjective

def matrixEquiv (c : S.toClassicalGroup.CoverData) (hs : s ≠ .M) :
    T.G s z ≃* S.space.realGroup :=
  MulEquiv.ofBijective (projection u)
    ⟨(c.standard.faithful (u.kind.symm ▸ hs)).comp u.group.symm.injective,projection_onto u⟩

def projected (u : Position C S s z) (P : Submodule ℂ S.V) :
    parabolic u P →* stabilizer S P :=
  ((projection u).comp (parabolic u P).subtype).codRestrict _ (fun x ↦ x.property)

theorem projected_onto (P : Submodule ℂ S.V) : Function.Surjective (projected u P) := by
  intro g
  obtain ⟨x,hx⟩ := projection_onto u g.val
  have h : x ∈ parabolic u P := show projection u x ∈ stabilizer S P from hx.symm ▸ g.property
  exact ⟨⟨x,h⟩,Subtype.ext hx⟩

end Flag

end BMSZ.Theory.MixedParameter

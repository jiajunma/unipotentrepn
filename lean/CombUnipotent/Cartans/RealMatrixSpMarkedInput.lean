import CombUnipotent.Cartans.RealMatrixSpMarkedTable
import CombUnipotent.Cartans.FamilyPacket

/-! # Reading the real symplectic and metaplectic packet from a space of the given signature -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeSpModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Regular Standard CartanSp CartanSp.Langlands
open Cartans Orbit Symbols Continuation
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {n : ℕ} {H H' : Subgroup (V ≃ₗ[ℂ] V)}

variable {xs : DualPart} {K : Type} [Group K] {s : Analysis.Kind} {z : Orbit.Signs}
  (h : DualOrbit xs (root s)) (D : K ≃* integralPair xs s) (hz : Form xs s z)
  (hs : s = .C ∨ s = .M) (d : Input C (rank xs s))

open DualPart DualPart.Weyl

include h hz hs in
omit [FiniteDimensional ℂ V] in
theorem input (he : C.ε = -1) (hd : C.d = -1) (hc : C.gradingSignature = z) :
    Input C (rank xs s) := by
  have hdim := form_split h hz
  rw [← rankG_eq h,← rankB_eq h] at hdim
  have heq : z.1 = z.2 := by rcases hs with rfl|rfl <;> exact hz.allowed
  have ho : oddDimension (root s) = 0 := by rcases hs with rfl|rfl <;> rfl
  refine ⟨he,hd,hc.trans (Prod.ext ?_ ?_)⟩ <;> simp only [rank] <;> omega

def givenTable := subgroupTable (decide (s = .M)) D (order _ _) d

include hs in
theorem given_geometry (i : Branch) :
    Nonempty ((givenTable D d).Geometry (finiteTable h i D hz)) := by
  obtain ⟨p,q⟩ := z
  rcases hs with rfl|rfl
  · exact geometric false D (order _ _) d
  · exact geometric true D (order _ _) d

end BMSZ.Counting.RealMatrix.TypeSpModel

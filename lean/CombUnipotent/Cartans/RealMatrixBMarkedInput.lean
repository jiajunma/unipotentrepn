import CombUnipotent.Cartans.RealMatrixBMarkedTable

/-! # The actual type B orbit geometry in any compatible signature -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Regular CartanB CartanB.Langlands
open Cartans Orbit Symbols Continuation
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q : ℕ} {xs : DualPart} {K : Type} [Group K]

omit [FiniteDimensional ℂ V] in
theorem input (h : DualOrbit xs (root .B)) (hz : Form xs .B (p,q)) (he : C.ε = 1)
    (hd : C.d = 1) (hs : C.gradingSignature = (p,q)) : Input C p q :=
  ⟨he,hd,hs,⟨_,total_rank h hz⟩⟩

variable {s : Analysis.Kind} {z : Signs} (h : DualOrbit xs (root s))
  (D : K ≃* integralPair xs s) (hz : Form xs s z) (hs : s = .B)
  (d : Input C z.1 z.2)

def givenTable : OrbitTable K := by
  subst s
  obtain ⟨p,q⟩ := z
  exact subgroupTable h D (coordinateOrder h hz) d

theorem given_geometry (i : Branch) :
    Nonempty ((givenTable h D hz hs d).Geometry (finiteTable h i D hz)) := by
  subst s
  obtain ⟨p,q⟩ := z
  exact geometric h D (coordinateOrder h hz) d

end BMSZ.Counting.RealMatrix.TypeBModel

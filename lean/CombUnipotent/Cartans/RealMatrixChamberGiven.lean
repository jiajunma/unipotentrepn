import CombUnipotent.Cartans.RealMatrixChamberRows

/-! # The chamber data on a given classical space -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable.ChamberModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit RealMatrix CartanQ CartanQ.Langlands
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {xs : DualPart} {K : Type} [Group K]
  {s : Analysis.Kind} {z : Signs} (h : DualOrbit xs (root s))
  (D : K ≃* integralPair xs s) (hz : Form xs s z)

def givenB (hs : s = .B) (d : TypeBModel.Input C z.1 z.2) :
    (TypeBModel.givenTable h D hz hs d).Chambers := by
  subst s
  obtain ⟨p,q⟩ := z
  exact oddRows h D _ d

def givenD (hs : s = .D) (d : TypeDModel.Input C z.1 z.2 xs) :
    (TypeDModel.givenTable h D hz hs d).Chambers := by
  subst s
  obtain ⟨p,q⟩ := z
  exact evenRows D _ d

def givenSp (d : TypeSpModel.Input C (TypeSpModel.rank xs s)) :
    (TypeSpModel.givenTable D d).Chambers :=
  realRows (decide (s = .M)) D _ d

def givenQ (i : Branch) (d : Input C s z) :
    (givenTable h i D hz d).Chambers := by
  obtain ⟨p,q⟩ := z
  cases s <;> try solve | exfalso; have hk := d.kind; simp at hk
  · exact quaternionicC h i D d.sympl
  · exact quaternionicD h i D (d.orth h hz)

end BMSZ.Counting.Cartans.OrbitTable.ChamberModel

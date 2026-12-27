import CombUnipotent.Cartans.RealMatrixPacketRegularTerms

/-! # Independence after restriction to the regular elements of each Cartan -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

open CartanB CartanB.Langlands

namespace RealLabels

variable {G L : Type} [Group G] [AddCommGroup L] {T : OrbitTable G}
  {M : T.Chambers} (D : T.RealLabels M L)

structure Locus where
  [topology : ∀ t, TopologicalSpace (D.H t)]
  regular (t : D.J) : Set (D.H t)
  dense (t : D.J) : Dense (regular t)
  continuous (t : D.J) (x : D.X t) : Continuous (D.param t x).atOrigin

namespace Locus

variable {D} (A : D.Locus)

abbrev Values := (t : D.J) → ↥(A.regular t) → ℂ

def restrict : Atom.Functions D.H →ₗ[ℂ] A.Values where
  toFun f t h := f t h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_on (p : Σ t, D.X t) (t : D.J) :
    @Continuous (D.H t) ℂ (A.topology t) _
      (Atom.character D.H (Atom.tag D.H D.weight (D.parameter p)) t) := by
  let _ := A.topology t
  obtain ⟨i,x⟩ := p
  change Continuous (Pi.single (M := fun u ↦ D.H u → ℂ) i (D.param i x).atOrigin t)
  by_cases h : t = i
  · subst t
    rw [Pi.single_eq_same]
    exact A.continuous i x
  · rw [Pi.single_eq_of_ne h]
    exact continuous_const

theorem independent :
    LinearIndependent ℂ (fun p : D.Terms ↦
      A.restrict (D.character p.1.1 p.2 p.1.2.out)) := by
  let _ := Fintype.ofFinite D.Terms
  apply Fintype.linearIndependent_iff.mpr
  intro f h
  apply Fintype.linearIndependent_iff.mp D.independent f
  funext t
  let _ := A.topology t
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
  apply Continuous.ext_on (A.dense t) _ continuous_const
  · intro x hx
    have he := congrArg (fun v : A.Values ↦ v t ⟨x,hx⟩) h
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at he
    rw [Finset.sum_apply]
    exact he
  · rw [show (∑ p : D.Terms, f p • D.character p.1.1 p.2 p.1.2.out t) =
        fun x ↦ ∑ p : D.Terms, f p • D.character p.1.1 p.2 p.1.2.out t x by
          ext; simp [Finset.sum_apply]]
    apply continuous_finsetSum
    intro p _
    have hh : Continuous (D.character p.1.1 p.2 p.1.2.out t) := A.continuous_on (D.term p) t
    exact (continuous_const (y := f p)).smul hh

def numerator : T.Numerator M A.Values where
  N i := D.N (D.torus i)
  normal i := D.normal i
  move := D.reindex
  square := D.square
  numerator i n w := A.restrict (D.character i n w)
  change i k z w := by rw [character,character,D.change]
  independent := A.independent

end Locus

end RealLabels

end BMSZ.Counting.Cartans.OrbitTable

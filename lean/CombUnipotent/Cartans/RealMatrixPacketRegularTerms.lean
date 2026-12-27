import CombUnipotent.Cartans.RealMatrixPacketRegularReturn

/-! # Each regular Weyl term retains both its quotient point and its Weyl element -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

open CartanB CartanB.Langlands

namespace RealLabels

variable {G L : Type} [Group G] [AddCommGroup L] {T : OrbitTable G}
  {M : T.Chambers} (D : T.RealLabels M L)

abbrev Terms := Σ x : T.Space, D.N (D.torus x.1)

def term (p : D.Terms) : Σ t, D.X t :=
  ⟨D.torus p.1.1, p.2 • ((show T.ambient from p.1.2.out) • D.seed p.1.1)⟩

theorem assigned (p : D.Terms) : D.point (D.term p).1 (D.term p).2 = p.1 := by
  let z := (show T.ambient from p.1.2.out) • D.seed p.1.1
  have e : D.point _ z = D.point _ (p.2 • z) := (D.quotient _ _ _).mpr ⟨p.2,rfl⟩
  exact e.symm.trans ((D.equivariant _ _ _).trans
    ((congrArg (T.shift _) (D.origin _)).trans (T.shift_out p.1)))

theorem term_injective : Function.Injective D.term := by
  rintro ⟨x,n⟩ ⟨y,m⟩ e
  have h : x = y := (D.assigned ⟨x,n⟩).symm.trans
    ((congrArg (fun p : Σ t, D.X t ↦ D.point p.1 p.2) e).trans (D.assigned ⟨y,m⟩))
  subst y
  apply congrArg (Sigma.mk x)
  apply D.unique x.1 ((show T.ambient from x.2.out) • D.seed x.1)
  exact eq_of_heq (Sigma.mk.inj e).2

def parameter (p : Σ t, D.X t) : Atom.Tag D.H D.weight := ⟨p.1,D.param p.1 p.2⟩

theorem parameter_injective : Function.Injective D.parameter := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  have he := congrArg Sigma.fst e
  change i = j at he
  subst j
  apply congrArg (Sigma.mk i)
  exact (D.param i).injective (eq_of_heq (Sigma.mk.inj e).2)

def character (i : T.C) (n : D.N (D.torus i)) (w : T.ambient) : Atom.Functions D.H :=
  Atom.character D.H (Atom.tag D.H D.weight (D.label i n w))

theorem independent :
    LinearIndependent ℂ (fun p : D.Terms ↦ D.character p.1.1 p.2 p.1.2.out) :=
  Atom.regular_characters D.H D.weight (D.parameter ∘ D.term)
    (D.parameter_injective.comp D.term_injective)

def numerator : T.Numerator M (Atom.Functions D.H) where
  N i := D.N (D.torus i)
  normal i := D.normal i
  move := D.reindex
  square := D.square
  numerator := D.character
  change i k z w := by rw [character,character,D.change]
  independent := D.independent

end RealLabels

end BMSZ.Counting.Cartans.OrbitTable

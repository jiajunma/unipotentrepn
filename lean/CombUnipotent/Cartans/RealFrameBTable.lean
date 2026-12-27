import CombUnipotent.Cartans.RealParameterBRepresentative
import CombUnipotent.Cartans.RealFrameGeometry

/-! # The real parameter table of the standard odd orthogonal Cartans -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Cartans Orbit Symbols
variable {t s r : ℕ} {A B G : Type} [Fintype A]

abbrev FrameOrbits (e : B ⊕ G ≃ Axis t s r A) :=
  MulAction.orbitRel.Quotient (IntegralWeyl B G) (CrossPoint e)

abbrev ParameterOrbits (e : B ⊕ G ≃ Axis t s r A) (d : ChoiceOfRoots t s r A) :=
  MulAction.orbitRel.Quotient (IntegralWeyl B G) (Classes e d)

def onOrbits (e : B ⊕ G ≃ Axis t s r A) (d : ChoiceOfRoots t s r A) :
    FrameOrbits e ≃ ParameterOrbits e d := by
  refine Quotient.congr (onPoints e d) ?_
  intro x y
  exact exists_congr fun u ↦ by simp only [← onPoints_action,(onPoints e d).injective.eq_iff]

theorem chosen {e : B ⊕ G ≃ Axis t s r A} {d : ChoiceOfRoots t s r A}
    (z : ParameterOrbits e d) :
    ∃ u : IntegralWeyl B G, u • point z.out.out =
      onPoints e d ((onOrbits e d).symm z).out.out.point := by
  let y := (onOrbits e d).symm z
  have hx : Quotient.mk _ (onPoints e d y.out) = z :=
    (congrArg (onOrbits e d) (Quotient.out_eq y)).trans (apply_symm_apply _ _)
  have hy : y.out.out.point = y.out := Quotient.out_eq _
  have hz : point z.out.out = z.out := Quotient.out_eq _
  have he : (Quotient.mk _ (onPoints e d y.out.out.point) : ParameterOrbits e d) =
      Quotient.mk _ (point z.out.out) := by rw [hy,hx,hz,Quotient.out_eq]
  exact Quotient.eq.mp he

variable {xs : DualPart} {p q : ℕ} {K : Type} [Group K]
abbrev Orders (xs : DualPart) (p q : ℕ) := ∀ x : Cartan p q, CartanB.Coordinates xs ≃ x.axes
abbrev RootsAt (x : Cartan p q) :=
  ChoiceOfRoots x.t (compact p q x).s (compact p q x).r (Fin x.a)

variable (o : Orders xs p q) (d : ∀ x : Cartan p q, RootsAt x)
  (hd : ∀ x, Covariant (d x))

abbrev All (o : Orders xs p q) (d : ∀ x : Cartan p q, RootsAt x) :=
  Σ x : Cartan p q, ParameterOrbits (o x) (d x)

def enumerate : AllOrbits o ≃ All o d := Equiv.sigmaCongrRight fun x ↦ onOrbits (o x) (d x)

@[instance_reducible] def cardinal (h : DualOrbit xs (root .B)) : Fintype (All o d) := by
  letI := allFinite h o
  exact Fintype.ofEquiv _ (enumerate o d)

variable (h : DualOrbit xs (root .B)) (D : K ≃* integralPair xs .B)

/-- Representatives are chosen in the real character families, independently
of the representatives used for finite frames. -/
def table (hd : ∀ x, Covariant (d x)) (h : DualOrbit xs (root .B)) (D : K ≃* integralPair xs .B) :
    OrbitTable K where
  ambient := IntegralWeyl (Bpart xs .B).I (Gpart xs .B).I
  incl := (integral xs).toMonoidHom.comp D.toMonoidHom
  inj := (integral xs).injective.comp D.injective
  C := All o d
  index := cardinal o d h
  stab y := Stab y.2.out.out
  sign y := (imaginaryChar _ _ _ _).comp (conjugator (hd y.1) y.2.out.out)
  quadratic _ _ := imaginary_sq _

def compare : FullChange (table o d hd h D) (orbitTable h D o) where
  cross := MulEquiv.refl _
  integral _ := rfl
  index := (enumerate o d).symm
  compare y := Classical.choice (by
    obtain ⟨u,hu⟩ := chosen (d := d y.1) (e := o y.1) y.2
    exact select (hd y.1) y.2.out.out ((onOrbits (o y.1) (d y.1)).symm y.2).out.out u hu)

theorem geometry : Nonempty ((table o d hd h D).Geometry (orbitTable h D o)) :=
  ⟨(compare o d hd h D).geometry⟩

end BMSZ.Counting.CartanB.Langlands

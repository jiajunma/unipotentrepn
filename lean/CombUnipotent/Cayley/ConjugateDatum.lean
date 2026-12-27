import CombUnipotent.Cayley.ConjugateSquare

/-! # Transport of admissible isotropy characters before imposing any nonemptiness hypothesis -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}
variable {x y : Module.End ℂ V} {g i : G} (hg : (p.rep g).conj x = y)
open BMSZ.Analysis.SectionTen.Moment PolarOrbit.Graded
omit [FiniteDimensional ℂ V]

include hg

theorem back_mem (a : isotropy C y) :
    (p.rep g)⁻¹ * a.val * p.rep g ∈ isotropy C x := by
  obtain ⟨i,hi⟩ := p.onto _ a.prop.1
  have h : PolarOrbit.Central C y (p.rep i) := hi.symm ▸ a.prop.2
  rw [← hi,← map_inv,← map_mul,← map_mul]
  exact ⟨p.compact _,central_back hg h⟩

def back : isotropy C y →* isotropy C x where
  toFun a := ⟨_,back_mem hg a⟩
  map_one' := Subtype.ext (by
    change (p.rep g)⁻¹ * 1 * p.rep g = 1
    rw [mul_one,inv_mul_cancel])
  map_mul' a b := Subtype.ext (by
    change _ * (a.val*b.val) * _ = (_ * a.val * p.rep g) * ((p.rep g)⁻¹ * b.val * p.rep g)
    simp only [mul_assoc,mul_inv_cancel_left])

def pull (e : Datum p x) : isotropy C y →* ℂ := e.twist.comp (back hg)

theorem pull_polynomial (e : Datum p x) : PolarOrbit.Graded.Levi.AlgebraicOn (pull hg e) := by
  obtain ⟨P,hP⟩ := e.polynomial
  let T := (p.rep g).symm.conj.toLinearMap
  refine ⟨MvPolynomial.rename (fun φ ↦ φ ∘ₗ T) P,fun a ↦ ?_⟩
  change e.twist (back hg a) = _
  rw [hP,ev,ev,MvPolynomial.eval_rename]
  rfl

theorem pull_action (e : Datum p x) (j : G) (hj : PolarOrbit.Central C y (p.rep j)) :
    unvacuum p y (pull hg e) j = e.action (g⁻¹*j*g) := by
  have hi := central_back hg hj
  rw [Datum.action,unvacuum,unvacuum,dite_eq_left hj,dite_eq_left hi,char_back]
  congr 1
  apply congrArg e.twist
  apply Subtype.ext
  change (p.rep g)⁻¹ * p.rep j * p.rep g = p.rep (g⁻¹*j*g)
  rw [map_mul,map_mul,map_inv]

def transportDatum (e : Datum p x) : Datum p y where
  twist := pull hg e
  polynomial := pull_polynomial hg e
  square := square_forward hg (pull_action hg e) e.square

theorem transport_action (e : Datum p x) (j : G) (hj : PolarOrbit.Central C y (p.rep j)) :
    (transportDatum hg e).action j = e.action (g⁻¹*j*g) := pull_action hg e j hj

end Levi

end BMSZ.Cayley

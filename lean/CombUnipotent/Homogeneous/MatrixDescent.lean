import CombUnipotent.Homogeneous.QuadraticExpansion

/-! # An invariant regular coefficient on a subgroup descends to a matrix polynomial -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open OrbitFibre
open ClassicalSpace.PolarOrbit.Infinitesimal Graded

open MvPolynomial

namespace QuadraticExpansion

theorem coord [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (i : Coordinate V ⊕ Bool) :
    QuadraticExpansion s (fun g ↦ Stabilizer.coordinates s g i) := by
  rcases i with l|(_|_)
  · have h := matrix (s := s) (X l)
    simp only [ev,eval_X] at h
    exact h
  · exact inverse hs
  exact vacuum s

theorem polynomial [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s)
    (P : MvPolynomial (Coordinate V ⊕ Bool) ℂ) :
    QuadraticExpansion s (fun g ↦ eval (Stabilizer.coordinates s g) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h := matrix (s := s) (MvPolynomial.C c)
    simp only [ev,eval_C] at h ⊢
    exact h
  | add _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X _ i ha =>
    simp only [map_mul,eval_X]
    exact mul hs ha (coord hs i)

theorem descend (hs : AC.ClassicalCover s) {U : Subgroup G}
    (hu : s.rep.ker ≤ U) {f : G → ℂ} (h : QuadraticExpansion s f)
    (he : ∀ g j : U, s.rep g.val = s.rep j.val → f g.val = f j.val) :
    ∃ P : Moment.Poly V, ∀ g : U, f g.val = ev (s.rep g.val).toLinearMap P := by
  obtain ⟨A,B,hf⟩ := h
  rcases hs.sheets with ⟨P,hP⟩|⟨c,hc,hv,-,-⟩
  · exact ⟨A+P*B,fun g ↦ by rw [hf,map_add,map_mul,hP]⟩
  let d : U := ⟨c,hu (MonoidHom.mem_ker.mpr hc)⟩
  refine ⟨A,fun g ↦ ?_⟩
  have h₁ : s.rep (d*g).val = s.rep g.val := by
    change s.rep (c*g.val) = _
    rw [map_mul,hc,one_mul]
  have h₂ : s.vacuum (d*g).val = -s.vacuum g.val := by
    change s.vacuum (c*g.val) = _
    rw [map_mul,hv,neg_one_mul]
  have hm := he _ _ h₁
  rw [hf,hf,h₁,h₂] at hm
  rw [hf]
  linear_combination -hm / 2

end QuadraticExpansion

end BMSZ.Homogeneous

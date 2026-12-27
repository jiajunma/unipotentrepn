import CombUnipotent.Analysis.IntegralPolarTwist

/-! # Polynomial maps on a matrix cover -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

variable {V G E F T : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup T] [Module ℂ T] {Q : ClassicalSpace V} {s : Cover G Q}
  {f : G → E} {h : G → F}

def MatrixMap (s : Cover G Q) (f : G → E) : Prop :=
  ∃ P, Expression P ∧ ∀ g, P (Infinitesimal.point (s.rep g).toLinearMap) = f g

namespace MatrixMap

theorem constant (v : E) : MatrixMap s (fun _ ↦ v) :=
  ⟨_,Expression.constant _,fun _ ↦ rfl⟩

theorem add {g : G → E} (hf : MatrixMap s f) (hg : MatrixMap s g) :
    MatrixMap s (fun x ↦ f x + g x) := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨R,hR,hr⟩ := hg
  exact ⟨_,hP.add hR,fun x ↦ by rw [hp,hr]⟩

theorem post (hf : MatrixMap s f) (a : E →ₗ[ℂ] F) :
    MatrixMap s (fun x ↦ a (f x)) := by
  obtain ⟨P,hP,hp⟩ := hf
  exact ⟨_,hP.post a,fun x ↦ by rw [hp]⟩

theorem pair (a : E →ₗ[ℂ] F →ₗ[ℂ] T) (hf : MatrixMap s f) (hh : MatrixMap s h) :
    MatrixMap s (fun x ↦ a (f x) (h x)) := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨R,hR,hr⟩ := hh
  exact ⟨_,Expression.pair a hP hR,fun x ↦ by rw [hp,hr]⟩

theorem smul {a : G → ℂ} (ha : MatrixMap s a) (hf : MatrixMap s f) :
    MatrixMap s (fun x ↦ a x • f x) := pair (LinearMap.lsmul ℂ E) ha hf

theorem sum {κ : Type*} (u : Finset κ) {p : κ → G → E} (hp : ∀ i, MatrixMap s (p i)) :
    MatrixMap s (fun x ↦ ∑ i ∈ u, p i x) := by
  induction u using Finset.induction_on with
  | empty => simpa using (constant (s := s) (0:E))
  | insert i u hi ih => simp only [Finset.sum_insert hi]; exact (hp i).add ih

theorem basis [FiniteDimensional ℂ E] (hf : ∀ φ : Dual ℂ E, MatrixMap s (fun x ↦ φ (f x))) :
    MatrixMap s f := by
  let B := Module.finBasis ℂ E
  have hh := sum Finset.univ (fun i ↦ (hf (B.coord i)).smul (constant (B i)))
  simpa only [Basis.coord_apply,B.sum_repr] using hh

theorem polynomial {κ : Type*} (r : G → κ → ℂ) (hr : ∀ i, MatrixMap s (fun g ↦ r g i))
    (q : MvPolynomial κ ℂ) : MatrixMap s (fun g ↦ eval (r g) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact constant _
  | add _ _ hi hj => simp only [map_add]; exact hi.add hj
  | mul_X _ i hi => simp only [map_mul,eval_X]; exact hi.smul (hr i)

theorem compose {κ : Type*} (r : G → κ → ℂ) (hr : ∀ i, MatrixMap s (fun g ↦ r g i))
    {P : (κ → ℂ) → E} (hP : Expression P) : MatrixMap s (fun g ↦ P (r g)) := by
  induction hP with
  | pure q m => exact (polynomial r hr q).smul (constant m)
  | add _ _ hi hj => exact hi.add hj

theorem coord (l : Coordinate V) : MatrixMap s (fun x ↦ l (s.rep x).toLinearMap) :=
  ⟨_,(Scalar.coord l).expression,fun _ ↦ rfl⟩

variable [FiniteDimensional ℂ V]

theorem matrix (s : Cover G Q) : MatrixMap s (fun g ↦ (s.rep g).toLinearMap) :=
  basis fun i ↦ coord i

theorem inv (hf : MatrixMap s f) : MatrixMap s (fun x ↦ f x⁻¹) := by
  obtain ⟨P,hP,hp⟩ := hf
  simp only [← hp,inv_rep]
  exact compose _ (fun i ↦ ((matrix s).post (Q.bilAdjoint Q)).post i) hP

theorem translates (hf : MatrixMap s f) : MatrixMap s (fun g h ↦ f (g*h)) := by
  obtain ⟨P,hP,hp⟩ := hf
  have hq (p : Poly V) :
      MatrixMap s (fun g h ↦ eval (Infinitesimal.point (s.rep (g*h)).toLinearMap) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact constant _
    | add _ _ hi hj => simp only [map_add]; exact hi.add hj
    | mul_X _ i hi =>
      simp only [map_mul,eval_X]
      let L : Module.End ℂ V →ₗ[ℂ] G → ℂ :=
        LinearMap.pi (fun h ↦ i.comp ((LinearMap.llcomp ℂ V V V).flip (s.rep h).toLinearMap))
      simp only [map_mul] at hi
      exact pair (LinearMap.mul ℂ (G → ℂ)) hi ((matrix s).post L)
  simp only [← hp]
  clear hp
  induction hP with
  | pure p m =>
    let L : (G → ℂ) →ₗ[ℂ] G → E :=
      LinearMap.pi fun h ↦ (LinearMap.proj h).smulRight m
    exact (hq p).post L
  | add _ _ hi hj => exact hi.add hj

end MatrixMap

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre

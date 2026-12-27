import CombUnipotent.Analysis.IntegralCompactVector

/-! # Continuation of identities and actions from compact matrix points -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable {E T : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup T] [Module ℂ T]
variable [FiniteDimensional ℂ V] (hc : Cycle.Covers s ρ)

include hc in
theorem continuation {f h : G → E} (hf : MatrixMap s f) (hh : MatrixMap s h)
    (he : ∀ k, f (ρ k) = h (ρ k)) (g : G) : f g = h g := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨H,hH,eh⟩ := hh
  have hz : F (Infinitesimal.point (s.rep g).toLinearMap) -
      H (Infinitesimal.point (s.rep g).toLinearMap) = 0 := by
    apply (hF.sub hH).compact_eq Q 0 _ _ (s.compact g)
    intro k hk
    obtain ⟨u,rfl⟩ := hc k hk
    rw [ef,eh,he,sub_self]
  rw [ef,eh] at hz
  exact sub_eq_zero.mp hz

theorem right {f : G → E} (hf : MatrixMap s f) (h : G) :
    MatrixMap s (fun g ↦ f (g*h)) :=
  hf.translates.post (LinearMap.proj h)

include hc in
theorem action (d : K →* Module.End ℂ E) (h : ∀ x, Extends s ρ (fun k ↦ d k x)) :
    ∃ r : G →* Module.End ℂ E, Algebraic s r ∧ ∀ k, r (ρ k) = d k := by
  choose T hT ht using h
  dsimp only at ht
  let R (g : G) : Module.End ℂ E := {
    toFun x := T x g
    map_add' x y := continuation hc (hT _) ((hT x).add (hT y))
      (fun k ↦ by rw [ht,ht,ht,map_add]) g
    map_smul' c x := by
      rw [RingHom.id_apply]
      exact continuation hc (hT _) ((MatrixMap.constant c).smul (hT x))
        (fun k ↦ by rw [ht,ht,map_smul]) g }
  have hr (k : K) : R (ρ k) = d k := LinearMap.ext fun x ↦ ht x k
  have ho : R 1 = 1 := by simpa only [map_one] using hr 1
  have hm (g l : G) : R (g*l) = R g * R l := by
    apply LinearMap.ext
    intro x
    refine continuation hc (right (hT x) l) (hT (R l x)) (fun k ↦ ?_) g
    rw [ht]
    refine continuation hc ((hT x).left (ρ k)) ((hT x).post (d k)) (fun u ↦ ?_) l
    rw [← map_mul,ht,ht,map_mul]
    rfl
  let r : G →* Module.End ℂ E := ⟨⟨R,ho⟩,hm⟩
  exact ⟨r,hT,hr⟩

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage

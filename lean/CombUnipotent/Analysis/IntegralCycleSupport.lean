import CombUnipotent.Analysis.IntegralCycleLift
import CombUnipotent.MYD.ThetaCoeffMatrix
import CombUnipotent.MYD.GoodFibreLift

/-! # Support and coefficientwise comparison on the prescribed signed fibre -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
variable (r : Reading s (C.momentRight D f) E η χ)
  (v : Vacuum s t γ w z η ν)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hk : ker f = ker (C.momentLeft D f)) (hn : IsNilpotent (C.momentLeft D f))
  (hg : C.d = ordinaryGrade (ordinary γ))
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

variable {ι : Type u} [Fintype ι]
  [Algebra (Poly W) (MvPolynomial ι ℂ)] [Algebra (Poly V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {bb : TargetMove (Poly W) (Poly V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  {xs : DualPart} {ξ : ι → ℂ} {x : Module.End ℂ V}

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
variable (U : PolynomialActions s t β aa bb) (c : Polarized C D xs α β)

open Graded
variable {b : Kind} {O : OrbitRanks V xs}

theorem weight_fibre (T : RowTests t x) {Y : Type u} [AddCommGroup Y] [Module ℂ Y]
    (w : T.rows → Y → Y) (hr : Realizes C b) (hx : x ∈ C.p) (hc : HasColumns x xs)
    (he : Fits C x E) : (weight T ν E).value w ∈ fibreSpan b xs C.gradingSignature := by
  change signs T E (fun i z ↦ scalar T ν i • w i z) ∈ _
  apply Submodule.sum_mem
  intro ε _
  apply (fibreSpan b xs C.gradingSignature).nsmul_mem
  have h := diagram_fits T he ε
  exact fibreSpan_mem ⟨_,diagram_typed T hr hx he ε,shape_of_fit hx hc h,
    (signature_eq hx hc.nilpotent h).symm,rfl⟩

theorem fibre_ext {a b' : MarkedCycle} {z : Signs} (ha : a ∈ fibreSpan b xs z)
    (hb : b' ∈ fibreSpan b xs z)
    (h : ∀ F : ILS, MYD.Typed b F → HasShape F.unmark xs → sig F.unmark = z →
      a F.marked = b' F.marked) : a = b' := by
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨p,hp⟩ := Finsupp.support_nonempty_iff.mpr hn
  obtain ⟨F,ht,hs,hz,he⟩ := fibreSpan_support ((fibreSpan b xs z).sub_mem ha hb) p hp
  have hp' : F.marked = p := by
    have hu := congrArg (fun w : MarkedCycle ↦ w p) he
    by_contra hne
    simp [generator,hne] at hu
  apply Finsupp.mem_support_iff.mp hp
  rw [← hp',_root_.sub_apply,h F ht hs hz,sub_self]

namespace Indexed
variable (J : Indexed (dualCover t) O)

theorem lift_fibre (hr : Realizes C b) :
    (J.table ν).lift U c d ∈ fibreSpan b xs C.gradingSignature := by
  rw [J.lift_eq]
  apply Submodule.sum_mem
  intro i _
  unfold summand geometric
  split
  · exact weight_fibre _ _ hr (J.slice i) (O.column i i.prop) (J.fits i)
  exact Submodule.zero_mem _

theorem term_fibre (A : Indexed t O) {Y : Type u} [AddCommGroup Y]
    [Module (Poly V) Y] [Module ℂ Y] [IsScalarTower ℂ (Poly V) Y]
    {w : H → Y →+ Y} (h : Polarized.Compatible t w) (hr : Realizes C b) (i : O.points) :
    A.term ν h i ∈ fibreSpan b xs C.gradingSignature :=
  weight_fibre (A.tests i) (ν := ν) (fun j ↦ h.fibre (fixes (A.tests i) j))
    hr (A.slice i) (O.column i i.prop) (A.fits i)

end Indexed

end BMSZ.Analysis.SectionTen.Moment.Cycle

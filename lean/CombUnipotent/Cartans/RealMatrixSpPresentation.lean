import CombUnipotent.Cartans.RealMatrixSpRead

/-! # Diagonalizing the full centralizer of a simple element -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Regular Standard Sum
variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

open Lines
namespace Layout
variable {R : Element C} (X : R.Layout)

open FormData Change

def chart : Chart X.t X.s X.r (Fin X.a) :=
  ⟨signs (C := C),X.single,X.real⟩

def value (i : X.Index) := (X.axes i).val

theorem distinct : Function.Injective X.value := Subtype.val_injective.comp X.axes.injective

theorem separable : separates {X.value} := fun _ _ h ↦ ⟨_,rfl,X.distinct.ne h⟩

theorem diagonal (x : V) : X.iso.map (R.op x) = scales X.value (X.iso.map x) := by
  funext i
  have hb (j : X.Index) : R.op (X.basis j) = X.value j • X.basis j := by
    rw [X.basis_eq]
    exact HasEigenvector.apply_eq_smul (X.eigen j)
  have he : (X.basis.coord i).comp R.op = X.value i • X.basis.coord i := by
    apply X.basis.ext
    intro j
    by_cases h : j = i <;> simp [hb,h,Ne.symm]
  exact (DFunLike.congr_fun he x).trans (mul_comm _ _)

theorem commutes (g : V ≃ₗ[ℂ] V) : Commute R.op g.toLinearMap ↔
    centralizes (X.iso.transfer g) {X.value} := by
  constructor
  · rintro hc _ (rfl : _ = X.value) y
    obtain ⟨x,rfl⟩ := X.iso.map.surjective y
    rw [← X.diagonal,X.iso.transfer_map,X.iso.transfer_map,← X.diagonal]
    exact congrArg X.iso.map (DFunLike.congr_fun hc.eq.symm x)
  · intro hc
    apply LinearMap.ext
    intro x
    have hx := hc _ rfl (X.iso.map x)
    rw [← X.diagonal,X.iso.transfer_map,X.iso.transfer_map,← X.diagonal] at hx
    exact X.iso.map.injective hx.symm

def position : Standard.Position C (centralizer C {R.op}) X.chart where
  he := rfl
  hd := rfl
  P := X.iso
  forward := by
    rintro g ⟨hg,_,hc⟩
    obtain ⟨z,hz⟩ := X.chart.central (X.iso.transfer_real hg) X.separable
      ((X.commutes g).mp (hc _ rfl))
    exact ⟨z,fun x ↦ (X.iso.transfer_map g x).symm.trans (hz _)⟩
  back := by
    intro z
    obtain ⟨f,hf,hd,he⟩ := X.chart.realize z
    let g := X.iso.symm.transfer f
    have ht : X.iso.transfer g = f := X.iso.symm.transfer_back f
    refine ⟨g,⟨X.iso.symm.transfer_real hf,(X.iso.symm.transfer_det f).trans hd,?_⟩,?_⟩
    · rintro _ (rfl : _ = R.op)
      rw [X.commutes,ht]
      exact centralizes_of_scale _ _ he
    · intro x
      rw [← X.iso.transfer_map,ht,he]

end Layout

end Element

end BMSZ.Counting.RealMatrix.Regular

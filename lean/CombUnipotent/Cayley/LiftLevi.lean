import CombUnipotent.Cayley.LiftKernel

/-! # Levi decomposition for the preimage of the stabilizer, Construction p. 63 -/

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
namespace Lift
variable {a b : V ≃ₗ[ℂ] V} {i j : G}

variable (H : Standard p η) (t : Normal C)

def conjugation : triple p t →* MulAut (radical H t) :=
  MulAut.conjNormal.comp (embed p t)

abbrev product := SemidirectProduct (radical H t) (triple p t) (conjugation H t)

def multiply : product H t →* point p t :=
  SemidirectProduct.lift (radical H t).subtype (embed p t) (fun _ ↦ rfl)

variable {H t}

theorem multiply_eq (x : product H t) :
    multiply H t x = x.left.val * embed p t x.right := rfl

theorem right (x : product H t) : project H t (multiply H t x) = x.right := by
  rw [multiply_eq,map_mul,MonoidHom.mem_ker.mp x.left.prop,split,one_mul]

theorem unique (x : point p t) : ∃! y : product H t, multiply H t y = x := by
  let b := project H t x
  have hk : x * (embed p t b)⁻¹ ∈ radical H t := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,split]
    exact mul_inv_cancel b
  refine ⟨⟨⟨_,hk⟩,b⟩,inv_mul_cancel_right x _,fun y h ↦ ?_⟩
  have he : y.right = b := (right y).symm.trans (congrArg (project H t) h)
  refine SemidirectProduct.ext (Subtype.ext ?_) he
  change y.left.val * embed p t y.right = x at h
  rw [he] at h
  exact eq_mul_inv_of_mul_eq h

def semidirect (H : Standard p η) (t : Normal C) : product H t ≃* point p t :=
  MulEquiv.ofBijective (multiply H t) ⟨fun _ y h ↦ (unique (H := H) (multiply H t y)).unique h rfl,
    fun x ↦ (unique x).exists⟩

end Lift

end Levi

end BMSZ.Cayley

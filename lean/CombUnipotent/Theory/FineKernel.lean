import CombUnipotent.Theory.FineExteriorHom
import CombUnipotent.Theory.InductionKernel

/-! # The kernel of the projection on compact multiplicity spaces -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory Module
open UnitaryLift (ShortExact)
namespace FineExterior
variable {G K J : Type} [Group G] [Group K] {i : K →* G}
  {T : Action K} {U X Y : Action G}

def post (i : K →* G) (T : Action K) {f : U.V →L[ℂ] X.V}
    (h : U.Intertwines X f) : Hom i T U →ₗ[ℂ] Hom i T X where
  toFun u := ⟨f.comp u.val,fun k v ↦ by
    change f (u.val (T.act k v)) = X.act _ (f (u.val v))
    rw [mem.mp u.property,h]⟩
  map_add' u v := by ext x;exact map_add f (u.val x) (v.val x)
  map_smul' c u := by ext x;exact map_smul f c (u.val x)

variable (e : ShortExact U X Y)

theorem injective (i : K →* G) (T : Action K) :
    Function.Injective (post i T e.inc) := by
  intro u v h
  ext x
  exact e.closed.injective (congrArg (fun f : Hom i T X ↦ f.val x) h)

def preimage (f : Hom i T X) (h : post i T e.proj f = 0) : Hom i T U := by
  let u := f.val.codRestrict (LinearMap.ker e.q.toLinearMap)
    (fun x ↦ congrArg (fun g : Hom i T Y ↦ g.val x) h)
  let v := e.toKernel.symm.toContinuousLinearMap.comp u
  have he (x : T.V) : e.i (v x) = f.val x := by
    rw [← e.toKernel_val]
    exact congrArg Subtype.val (e.toKernel.apply_symm_apply (u x))
  refine ⟨v,fun k x ↦ e.closed.injective ?_⟩
  rw [he,e.inc,he,mem.mp f.property]

theorem exact (i : K →* G) (T : Action K) :
    Function.Exact (post i T e.inc) (post i T e.proj) := by
  intro f
  constructor
  · intro h
    refine ⟨preimage e f h,?_⟩
    ext x
    change e.i (e.toKernel.symm _) = f.val x
    rw [← e.toKernel_val,e.toKernel.apply_symm_apply]
    rfl
  rintro ⟨u,rfl⟩
  ext x
  have h : e.i (u.val x) ∈ LinearMap.ker e.q.toLinearMap := by
    rw [e.exactness]
    exact ⟨_,rfl⟩
  exact h

end FineExterior

end BMSZ.Theory

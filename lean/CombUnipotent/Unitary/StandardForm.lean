import CombUnipotent.Unitary.NilpotentClass
import CombUnipotent.Unitary.StringRealization
import CombUnipotent.Orbit.ComplexExistence

/-! # Realizing a prescribed signed diagram on a fixed Hermitian space -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Isometry
open Hermitian
variable {f : V ≃ₗ[ℂ] W} {F : SYD} {xs : DualPart}

theorem Preserves.transfer (h : Preserves Q R f) (X : Adjoint Q T) :
    Adjoint R (f.conj T) where
  nonsingular x hx := by
    obtain ⟨x,rfl⟩ := f.surjective x
    rw [X.nonsingular x (fun y ↦ (h x y).symm.trans (hx _)),map_zero]
  adj x y := by
    obtain ⟨x,rfl⟩ := f.surjective x
    obtain ⟨y,rfl⟩ := f.surjective y
    change R.B (f (T (f.symm (f x)))) (f y) = R.B (f x) (f (T (f.symm (f y))))
    rw [f.symm_apply_apply,f.symm_apply_apply,h,h,X.adj]

theorem Preserves.related (h : Preserves Q R f) (T : Module.End ℂ V) :
    Related Q R T (f.conj T) := by
  refine ⟨f,h,fun x ↦ ?_⟩
  change f (T (f.symm (f x))) = _
  rw [f.symm_apply_apply]

variable [FiniteDimensional ℂ V]

theorem read_signature (X : Adjoint Q T) (hc : HasColumns T xs) :
    (X.read xs.length).sig = Q.indices ⊤ := by
  have he := X.read_power hc.kill 0
  rw [powers_zero] at he
  exact he

theorem realize (Q : Hermitian V) (h : Regular Q) (hc : F.cols = xs)
    (hs : F.sig = Q.indices ⊤) :
    ∃ (T : Module.End ℂ V) (X : Adjoint Q T), HasColumns T xs ∧ X.read xs.length = F := by
  let M := String.blocks F
  have X := String.model M
  obtain ⟨f,hf⟩ := (classify (Q := String.H M) X.nonsingular h).mpr
    ((String.signature F).trans hs)
  have hm : HasColumns (String.X M) xs := hc ▸ String.columns F
  let Y := hf.transfer X
  refine ⟨_,Y,hm.conj f,?_⟩
  rw [← (hf.related _).read X Y,← hc,len_cols]
  exact String.realize F

end Isometry

end BMSZ.TypeA.Induction

import CombUnipotent.Orbit.RealClasses
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Existence of complex compact orbits with any prescribed signed rows -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

variable {l : ℕ} (A : StringFamily C l)

theorem vacant (h : x ^ n = 0) (a : ℂ) :
    finrank ℂ (C.kernelEndPiece x n a) = 0 := by
  have hu : C.kernelEnd x n a = ⊥ := by
    rw [kernelEnd,h,range_zero,inf_bot_eq]
  have hm := C.kernelEndPiece_add_finrank x n a
  have h0 : finrank ℂ (C.kernelEnd x n a) = 0 := by rw [hu,finrank_bot]
  omega

omit [FiniteDimensional ℂ V] in
theorem Realizes.row {k : Kind} (h : Realizes C k) : RowType C k 0 := by
  refine ⟨by rw [pow_zero,mul_one]; exact h.1,?_⟩
  rw [h.2,h.1]
  cases k <;> norm_num [BMSZ.Orbit.orthogonal,ordinaryGrade,oddFree,quaternionic]

theorem Frame.fits {A : StringFamily C l} (H : Frame A)
    (he : A.element.read l = E.unmark) : Fits C H.X E := by
  apply fits_iff.mpr
  intro n
  rw [← he,A.read,value,List.getD_eq_getElem?_getD]
  by_cases hn : n < l
  · have h' : n < (List.ofFn fun i ↦ (A.M i).space.gradingSignature).length :=
      by simpa using hn
    rw [List.getElem?_eq_getElem h',Option.getD_some,List.getElem_ofFn,
      H.piece ⟨n,hn⟩ 1,H.piece ⟨n,hn⟩ (-1)]
    rfl
  have h' : H.X ^ n = 0 := pow_eq_zero_of_le (by omega) H.power
  rw [vacant h',vacant h',List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hn)]
  rfl

variable {k : Kind}

theorem matrix (h : Realizes C k) (ht : Typed k E.unmark)
    (hs : sig E.unmark = C.gradingSignature) :
    ∃ x ∈ C.p, IsNilpotent x ∧ Fits C x E := by
  obtain ⟨A,he⟩ := ht.family h.row
  obtain ⟨H⟩ := frame A ((congrArg sig he).trans hs)
  exact ⟨H.X,H.mem,⟨_,H.power⟩,H.fits he⟩

theorem columns {xs : DualPart} (h : Realizes C k) (ht : Typed k E.unmark)
    (hs : sig E.unmark = C.gradingSignature) (hp : HasShape E.unmark xs) :
    ∃ x ∈ C.p, HasColumns x xs ∧ Fits C x E := by
  obtain ⟨x,hx,hn,he⟩ := matrix h ht hs
  have hc := diagram_columns hx hn he
  exact ⟨x,hx,hc.change hp,he⟩


end BMSZ.ClassicalSpace.PolarOrbit.Graded

import CombUnipotent.Analysis.IntegralCycleAssignment
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # A finite set of all signed orbit indices with the prescribed columns -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {x y : Module.End ℂ V} {a : ℂ} {xs : DualPart}


open Graded

def indices (C : ClassicalSpace V) (xs : DualPart) : Set SYD.Point :=
  {j | ∃ x ∈ C.p, HasColumns x xs ∧ ∃ E : ILS, Fits C x E ∧ SYD.point E.unmark = j}

theorem indices_finite (C : ClassicalSpace V) (xs : DualPart) : (indices C xs).Finite := by
  let B := Fin (finrank ℂ V + 1)
  let f (a : Fin xs.length → B × B) :=
    SYD.point (List.ofFn fun i ↦ ((a i).1.val,(a i).2.val))
  refine (Set.finite_range f).subset ?_
  rintro j ⟨x,hx,hc,E,hE,rfl⟩
  have hl (n : ℕ) (a : ℂ) : finrank ℂ (C.kernelEndPiece x n a) < finrank ℂ V + 1 := by
    have := C.kernelEndPiece_add_finrank x n a
    have := (C.kernelEnd x n a).finrank_le
    omega
  let v (i : Fin xs.length) : B × B :=
    (⟨_,hl i 1⟩,⟨_,hl i (-1)⟩)
  refine ⟨v,?_⟩
  have he := read_matrix C hc.kill
  have hp := (point_iff he hE).mpr (fun _ _ _ ↦ rfl)
  rw [MYD.positive_unmark] at hp
  exact hp

theorem indices_iff {k : Kind} (h : Realizes C k) (j : SYD.Point) :
    j ∈ indices C xs ↔ ∃ E : SYD, SYD.Typed k E ∧ SYD.sig E = C.gradingSignature ∧
      SYD.HasShape E xs ∧ SYD.point E = j := by
  constructor
  · rintro ⟨x,hx,hc,E,hE,rfl⟩
    obtain ⟨a,b,c⟩ := (matrix_iff h).mp ⟨x,hx,hc,hE⟩
    exact ⟨_,a,b,c,rfl⟩
  rintro ⟨E,a,b,c,rfl⟩
  have hp : ∃ x ∈ C.p, HasColumns x xs ∧ Fits C x (MYD.positive E) := by
    rw [matrix_iff h,MYD.positive_unmark]
    exact ⟨a,b,c⟩
  obtain ⟨x,hx,hc,he⟩ := hp
  exact ⟨x,hx,hc,_,he,congrArg SYD.point (MYD.positive_unmark E)⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle

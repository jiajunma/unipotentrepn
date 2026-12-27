import CombUnipotent.Analysis.IntegralMarkOrbitParity

/-! # Signed diagrams classify all actual complex compact orbits -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

variable {k : Kind} {xs : DualPart}

theorem typed_rows {L : SYD} (hx : x ∈ C.p) (hr : RowType C k n)
    (h : ∀ i, value L i =
      (finrank ℂ (C.kernelEndPiece x (n+i) 1),finrank ℂ (C.kernelEndPiece x (n+i) (-1)))) :
    Typed k L := by
  induction L generalizing n k with
  | nil => trivial
  | cons s L ih =>
    refine ⟨?_,ih hr.next (fun i ↦ ?_)⟩
    · have h' := h 0
      rw [value_zero,hd_cons,add_zero] at h'
      rw [h']
      exact row_ok hx hr
    · rw [show n+1+i = n+(i+1) by omega]
      exact h (i+1)

theorem typed (h : Realizes C k) (hx : x ∈ C.p) (hE : Fits C x E) : Typed k E.unmark := by
  apply typed_rows hx h.row
  intro i
  rw [zero_add]
  exact fits_iff.mp hE i

def diagramAt (C : ClassicalSpace V) (x : Module.End ℂ V) (l : ℕ) : SYD :=
  List.ofFn fun i : Fin l ↦
    (finrank ℂ (C.kernelEndPiece x i.val 1),finrank ℂ (C.kernelEndPiece x i.val (-1)))

theorem read_matrix (C : ClassicalSpace V) (hn : x ^ n = 0) :
    Fits C x (MYD.positive (diagramAt C x n)) := by
  rw [fits_iff,MYD.positive_unmark]
  intro i
  rw [diagramAt,value,List.getD_eq_getElem?_getD]
  by_cases hi : i < n
  · rw [List.getElem?_eq_getElem (by simpa using hi),Option.getD_some,List.getElem_ofFn]
  have h' : x ^ i = 0 := pow_eq_zero_of_le (by omega) hn
  rw [vacant h',vacant h',List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)]
  rfl

theorem matrix_iff (h : Realizes C k) :
    (∃ x ∈ C.p, HasColumns x xs ∧ Fits C x E) ↔
      Typed k E.unmark ∧ sig E.unmark = C.gradingSignature ∧ HasShape E.unmark xs := by
  refine ⟨?_,fun ⟨ht,hs,hh⟩ ↦ columns h ht hs hh⟩
  rintro ⟨x,hx,hc,he⟩
  exact ⟨typed h hx he,(signature_eq hx hc.nilpotent he).symm,shape_of_fit hx hc he⟩

theorem classify (h : Realizes C k) (hx : x ∈ C.p) (hc : HasColumns x xs) :
    ∃ E : ILS, Fits C x E ∧ Typed k E.unmark ∧ sig E.unmark = C.gradingSignature ∧
      HasShape E.unmark xs ∧ ∀ z ∈ C.p, IsNilpotent z →
      (Fits C z E ↔ ∃ i ∈ C.complexK, i.conj x = z) := by
  let M := MYD.positive (diagramAt C x xs.length)
  have he : Fits C x M := read_matrix C hc.kill
  refine ⟨M,he,typed h hx he,(signature_eq hx hc.nilpotent he).symm,
    shape_of_fit hx hc he,fun z hz hn ↦ ?_⟩
  rw [← same_iff hx hz hc.nilpotent hn]
  exact ⟨fun hf ↦ (point_iff he hf).mp rfl,
    fun hu i a ha ↦ (he i a ha).trans (hu i a ha)⟩

end BMSZ.ClassicalSpace.PolarOrbit.Graded

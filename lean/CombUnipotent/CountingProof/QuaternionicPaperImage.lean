import CombUnipotent.CountingProof.QuaternionicPaperInput
import CombUnipotent.CountingProof.QuaternionicPaperDescent
import CombUnipotent.CountingProof.QuaternionicCoefficients
import CombUnipotent.CountingProof.SelectedRecurrence

/-!
# The D* part of Counting 10.8 on the original cells

We keep the primitive selection fixed. Equal cardinality alone would
not identify the bijection. We show that its graph is precisely the
two cell conditions of Lemma 10.5.
-/

namespace BMSZ.Counting.Pieri
open Quaternionic DualPart Orbit

namespace Paper
open PBP.Redistribute
variable {P Q P' Q' : YoungDiagram}

/-- Erase the letter s on both sides and delete the first left column. -/
def shiftD (a : PaperD P Q) (b : PaperC P' Q') : Prop :=
  (∀ i j, eraseS (b.left.paint i j) = eraseS (a.left.paint i (j+1))) ∧
  (∀ i j, eraseS (b.right.paint i j) = eraseS (a.right.paint i j))

theorem unique_shift_D (hp : P' = P.shiftLeft) (hq : Q' = Q)
    [Finite (PaperD P Q)] (e : PaperD P Q ≃ PaperC P' Q') :
    ∃! d : PaperD P Q ≃ PaperC P' Q', ∀ a b, d a = b ↔ shiftD a b := by
  subst P' Q'
  choose f hf using fun a : PaperD P Q ↦ (lemma_3_7_D a).exists
  have inj : Function.Injective f := by
    intro a b hab
    apply (midD _ _).injective
    apply Subtype.ext
    rw [← (stepD_iff _ _).mp (hf a), ← (stepD_iff _ _).mp (hf b), hab]
  let d := Equiv.ofBijective f ⟨inj,(Finite.injective_iff_surjective_of_equiv e).mp inj⟩
  refine ⟨d,?_,?_⟩
  · intro a b
    exact ⟨fun he ↦ he ▸ (show shiftD a (d a) from hf a),
      fun h ↦ (lemma_3_7_D a).unique (hf a) h⟩
  · intro d' hd'
    exact Equiv.ext fun a ↦ (hd' a (d a)).mpr (hf a)

end Paper

variable {xs : DualPart} {w : PPSet}

theorem Dstar_shapes (h : OrbitInput xs .D) (hw : w ∈ selections xs .D) :
    w ∈ selections (orbitDescent xs .D) .C ∧
    L (orbitDescent xs .D) .C w = (L xs .D w).shiftLeft ∧
    R (orbitDescent xs .D) .C w = R xs .D w := by
  cases xs with
  | nil =>
    have he : w = ∅ := by simpa [selections,primitivePairs,regular] using hw
    subst w
    refine ⟨by simp [selections],?_,?_⟩
    · have a : L (orbitDescent [] .D) .C ∅ = ⊥ := by
        simp only [L,orbitDescent,shapes,regular,List.mergeSort_eq_insertionSort]
        rfl
      have b : L [] .D ∅ = ⊥ := by
        simp only [L,shapes,regular,List.mergeSort_eq_insertionSort]
        rfl
      rw [a,b]
      ext ⟨i,j⟩
      simp [YoungDiagram.mem_shiftLeft]
    · simp only [R,orbitDescent,shapes,regular,List.mergeSort_eq_insertionSort]
      rfl
  | cons x xs =>
    have he := shapes_descend (x :: xs) (show RootType.IsLiftFrom .D .C from Or.inl rfl)
      (wp := w) (by simp [PPSet.hasPair_one])
    rw [h.regular] at he
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    exact ⟨h.step_selection hw,ha,hb⟩

/-- For each choice in (10.6) there is a unique bijection given by
the prescribed letters. At the zero orbit the target row is [1]. -/
theorem prop_10_8_Dstar_cells (h : OrbitInput xs .D) (hw : w ∈ selections xs .D) :
    ∃! d : OriginalD xs w ≃ OriginalC (orbitDescent xs .D) w,
      ∀ a b, d a = b ↔ Paper.shiftD a b := by
  obtain ⟨hw',hp,hq⟩ := Dstar_shapes h hw
  by_cases he : w = ∅
  · subst w
    let e := (constructionD h).trans ((prop_10_8_Dstar h).trans
      (constructionC h.descent).symm)
    have : Finite (OriginalD xs ∅) := Finite.of_injective _ (constructionD h).injective
    exact Paper.unique_shift_D hp hq e
  · have : IsEmpty (OriginalD xs w) := ⟨fun a ↦ he (paper_selection_D h hw a)⟩
    have : IsEmpty (OriginalC (orbitDescent xs .D) w) :=
      ⟨fun a ↦ he (paper_selection_C h.descent hw' a)⟩
    exact Paper.unique_shift_D hp hq (Equiv.equivOfIsEmpty _ _)

end BMSZ.Counting.Pieri

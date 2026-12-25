import CombUnipotent.Orbit.StringFamily
import CombUnipotent.Orbit.FormClassification
import CombUnipotent.Orbit.Conjugate

/-! # Every signed diagram occurs on the specified real classical space -/

noncomputable section

namespace BMSZ.Orbit
open Module SYD ClassicalSpace Analysis

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {s : Kind} {E : SYD} {k : ℕ}

theorem SYD.Typed.level (h : Typed s E) (hs : RowType C s k) (n : ℕ) :
    ∃ t, RowType C t (k+n) ∧ RowOK t (value E n) := by
  induction n generalizing s E k with
  | zero => exact ⟨s,hs,h.head⟩
  | succ n ih =>
    rw [value_succ,show k+(n+1) = k+1+n by omega]
    exact ih h.tail hs.next

/-- Supply the multiplicity spaces, including the zero spaces at
all missing row lengths, from the four real classical models. -/
theorem SYD.Typed.family (h : Typed s E) (hs : RowType C s 0) :
    ∃ A : StringFamily C E.length, A.element.read E.length = E := by
  choose t ht hu using fun i : Fin E.length ↦ h.level hs i.val
  let M (i : Fin E.length) := RowModel.model (t i) (value E i.val)
  have hd (i : Fin E.length) : RowType (M i).space (t i) 0 := RowModel.type _ _
  let A : StringFamily C E.length := {
    M := M
    d := fun i ↦ by simpa only [zero_add] using (ht i).dot.trans (hd i).eq_dot.symm
    square := fun i ↦ (ht i).square.trans (hd i).square.symm }
  refine ⟨A,?_⟩
  rw [A.read]
  apply List.ext_getElem (by rw [List.length_ofFn])
  intro i _ hi
  rw [List.getElem_ofFn]
  exact (RowModel.signature (hu ⟨i,hi⟩)).trans (by
    simp only [value,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some])

variable [FiniteDimensional ℂ V]

theorem SYD.Typed.realize (h : Typed s E) (hs : RowType C s 0)
    (hz : sig E = C.gradingSignature) :
    ∃ (T : Module.End ℂ V) (ht : RealElement C T), T^E.length = 0 ∧ ht.read E.length = E := by
  obtain ⟨A,ha⟩ := h.family hs
  have he : A.family.space.gradingSignature = C.gradingSignature :=
    (A.element.read_signature A.nilpotent).symm.trans ((congrArg sig ha).trans hz)
  obtain ⟨e,hf⟩ := (cartan_classification (C := A.family.space) (D := C) rfl rfl).mpr he
  have hc := Conjugate.of_preserves hf.toPreserves A.X
  exact ⟨_,hc.realElement A.element,hc.nilpotent A.nilpotent,(hc.read _ _ _).symm.trans ha⟩

/-- Both necessity and sufficiency in Definition 9.1 and (9.9).
The cutoff may include any number of zero groups at the end. -/
theorem signed_exists_iff (hs : RowType C s 0) (E : SYD) :
    (∃ (T : Module.End ℂ V) (h : RealElement C T), T^E.length = 0 ∧ h.read E.length = E) ↔
      Typed s E ∧ sig E = C.gradingSignature := by
  refine ⟨?_,fun ⟨h,hz⟩ ↦ h.realize hs hz⟩
  rintro ⟨T,h,hn,hr⟩
  exact ⟨hr ▸ h.read_typed hs _,(congrArg sig hr).symm.trans (h.read_signature hn)⟩

theorem SYD.Typed.matrix (h : Typed s E) (hs : RowType C s 0)
    (hz : sig E = C.gradingSignature) :
    ∃ T : Module.End ℂ V, RealElement C T ∧ HasColumns T (cols E) ∧ HasRows C T E := by
  obtain ⟨T,ht,hn,hr⟩ := h.realize hs hz
  exact ⟨T,ht,hr ▸ ht.read_columns hn,hr ▸ ht.read_inertia hn⟩

end BMSZ.Orbit

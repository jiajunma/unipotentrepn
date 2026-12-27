import CombUnipotent.Cayley.Transport
import CombUnipotent.Cayley.Compatible

/-! # Existence in (9.5) with both prescribed nilpotent orbits -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Analysis SYD Moment Moment.Signed

variable {C : ClassicalSpace V} {s : Kind} {xs : DualPart} [FiniteDimensional ℂ V]

/-- Simultaneous realization with the original number of rows, including any
trailing rows of multiplicity zero. -/
theorem realize (hs : RowType C s 0) {E : SYD} (h : Typed s E) (hz : sig E = C.gradingSignature) :
    ∃ t : Normal C, t.E ^ E.length = 0 ∧ t.e.read E.length = E ∧ Reads C t.X E := by
  obtain ⟨A,he⟩ := h.family hs
  let t := Blocks.triple A
  have hr : t.e.read E.length = E := (Blocks.read A).trans he
  have hn : t.E ^ E.length = 0 := A.nilpotent
  have hh := t.e.read_signature hn
  rw [hr, hz] at hh
  obtain ⟨f,hf⟩ := (cartan_classification (C := (Blocks.total A).space) (D := C)
    rfl rfl).mpr hh.symm
  refine ⟨t.transport hf,(Conjugate.of_preserves hf.toPreserves t.E).nilpotent hn,
    (t.transport_E hf _).symm.trans hr,t.transport_reads hf ?_⟩
  exact Eq.mp (congrArg (Reads _ t.X) hr) (Blocks.rows A)

/-- Every prescribed graded orbit admits a representative from a compatible
homomorphism, in the precise normalization of (9.2). -/
theorem exists_hom (hs : RowType C s 0) (O : orbits C) :
    ∃ ρ, Compatible C ρ ∧ ρ Sl.X ∈ O.val := by
  obtain ⟨E,h,hz,he⟩ := (classification hs O).prop
  obtain ⟨t,_,_,hr⟩ := realize hs h hz
  refine ⟨t.hom,t.compatible,?_⟩
  rw [t.map_X,classification_mem hs,← he]
  exact ⟨t.minus,t.nilpotent,funext hr.rows⟩

theorem simultaneous (hs : RowType C s 0) (O : RealClasses C xs) :
    ∃ (t : Normal C) (hc : HasColumns t.E xs),
      RealClasses.ofMatrix t.e hc = O ∧ t.X ∈ (ofReal hs xs O).val := by
  have hm : O.label ∈ SignedAt s xs C.gradingSignature :=
    RealClasses.range hs xs ▸ Set.mem_range_self O
  obtain ⟨E,h,hc,hz,he⟩ := hm
  obtain ⟨t,hn,hr,ht⟩ := realize hs h hz
  have hx := t.e.read_columns hn
  rw [hr] at hx
  refine ⟨t,hx.change hc,RealClasses.injective ?_,(ofReal_mem hs O t.minus ht).mpr he⟩
  rw [RealClasses.label_matrix _ _ hn,hr,he]

end BMSZ.Cayley

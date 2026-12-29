import CombUnipotent.Annihilator.VermaWords

/-! # Descent of negative word generation to an arbitrary quotient -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem word_span {M : Fibre D.U} {v : M.V} (h : R.WordBasis M v) :
    Submodule.span ℂ (Set.range fun l ↦ M.d (word R.lower l) v) = ⊤ := by
  obtain ⟨b,hb⟩ := h
  refine top_unique (b.span_eq.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨m,rfl⟩
  obtain ⟨l,_,he⟩ := hb m
  exact ⟨l,he.symm⟩

theorem lowered_of_basis (pbw : R.VermaPBW) : R.Lowered := by
  intro ν M v h
  have e := R.word_span (pbw ν _ _ (R.presented_kernel ν) (R.presented_cyclic ν))
  let A := (R.relations ν).restrictScalars ℂ
  let p : (R.presented ν).V →ₗ[ℂ] M.V := A.liftQ (PBW.onVector M v) (fun _ hu ↦ h.1 hu)
  have he (u : D.U) : p ((R.presented ν).d u (R.vector ν)) = M.d u v := by
    rw [R.acts]
    rfl
  apply top_unique
  rintro x _
  obtain ⟨u,rfl⟩ := h.2 x
  rw [← he u]
  suffices ∀ y ∈ Submodule.span ℂ (Set.range fun l ↦ (R.presented ν).d
      (word R.lower l) (R.vector ν)), p y ∈ Submodule.span ℂ
        (Set.range fun l ↦ M.d (word R.lower l) v) from this _ (by rw [e]; trivial)
  intro y hy
  change y ∈ Submodule.span ℂ _ at hy
  induction hy using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨l,rfl⟩ := hy
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self l)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a z _ hx =>
    have hsm : p (a • z) = a • p z := p.map_smul a z
    rw [hsm]
    exact Submodule.smul_mem _ a hx

end Flag.Roots
end BMSZ.Counting.Continuation.AV

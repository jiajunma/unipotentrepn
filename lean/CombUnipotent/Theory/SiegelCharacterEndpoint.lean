import CombUnipotent.Theory.SiegelCharacterResidual

/-! # The exact content of Lemma 7.9(d) at the smallest allowed rank -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} (P : F.SiegelFactors)

open Analysis.Symplectic Analysis.Symplectic.Two QuotientDual StarExact
open RootDensity Module Closure StarExact.IntegralTests
attribute [local instance] model_poly polynormable_quotient first_quotient
  full_smul dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable (Z : F.Residue (Lower xs)) (hk : xs.sum = 2)

/-- The upper representation is precisely the zero-mean subspace. -/
def Upper (P : F.SiegelFactors) : Prop :=
  ∃ f : (∀ i, F.space i) →L[ℂ] (P.series (first s)).X,
    Function.Injective f ∧
    (∀ g w, f (piAct F.action g w) = (P.series (first s)).τ g (f w)) ∧
    (average (P.normalized (first s))).ker = f.range

include hk Z in
theorem of_upper (hs : Setup s xs q) (hc : s = .Cstar) (h : Upper P) :
    P.Decomposition := by
  obtain ⟨f,hi,hf,hr⟩ := h
  let B := P.normalized (first s)
  let e := residualLine Z hk
  let Q := e.symm.toContinuousLinearMap.comp (average B)
  have ht := P.natural (first s)
  have ho := average_onto B ht.continuous
    (fun t ↦ scalar_is_real _ (quaternion_real _ (.inl hc) ht t))
  have hd := (boundary _ hs (Submodule.zero_mem _) ht hc hk).2
  refine .residual hc Z (residual_signs Z hk) f Q hi hf (e.symm.surjective.comp ho) ?_ ?_
  · rw [← hr]
    ext x
    change e.symm (average B x) = 0 ↔ average B x = 0
    rw [← map_zero e.symm,e.symm.injective.eq_iff]
  · intro g x
    rw [lower_action Z hk]
    exact congrArg e.symm (average_invariant B ht.continuous hd g x)

include hk in
theorem endpoint_iff (hs : Setup s xs q) (hc : s = .Cstar)
    (hw : WeakOn (P.series (first s)).τ {d | Direction d}) :
    P.Decomposition ↔ Nonempty (F.Residue (Lower xs)) ∧ Upper P := by
  constructor
  · intro h
    cases h with
    | direct h => exact (h hc).elim
    | residual _ W _ f Q hi hf ho hr he =>
      exact ⟨⟨W⟩,f,hi,hf,(residual_kernel W hk (P.normalized _) Q ho he hw).symm.trans hr⟩
  · rintro ⟨⟨W⟩,h⟩
    exact of_upper P W hk hs hc h

end BMSZ.Theory.SiegelCharacter

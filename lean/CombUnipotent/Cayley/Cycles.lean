import CombUnipotent.Cayley.Fixed

/-! # Kostant–Sekiguchi and integral cycles of graded orbits -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Analysis SYD Moment Moment.Signed

variable {C : ClassicalSpace V} {s : Kind} {xs : DualPart} [FiniteDimensional ℂ V]

namespace KS

open Finsupp

/-- Cycles on actual graded orbits, with the same fixed columns as on the real side. -/
abbrev GradedCycle (C : ClassicalSpace V) (xs : DualPart) := atShape C xs →₀ ℤ

/-- Transport from real to graded cycles via the inverse of (9.5). -/
def cycles (hs : RowType C s 0) (xs : DualPart) :
    OrbitCycle C xs ≃ₗ[ℤ] GradedCycle C xs :=
  Finsupp.domLCongr (Signed.ofReal hs xs)

theorem cycles_at (hs : RowType C s 0) (m : OrbitCycle C xs) (O : atShape C xs) :
    cycles hs xs m O = m ((Signed.ofReal hs xs).symm O) := by
  rw [cycles,domLCongr_apply,domCongr_apply,equivMapDomain_apply]

theorem cycles_iff (hs : RowType C s 0) (m : OrbitCycle C xs) (b : GradedCycle C xs) :
    cycles hs xs m = b ↔ ∀ O R, correspondence hs (includeGraded O) = includeReal R →
      b O = m R := by
  constructor
  · rintro rfl O R h
    rw [cycles_at,← (fixed_iff hs O R).mp h,Equiv.symm_apply_apply]
  · intro h
    ext O
    rw [cycles_at]
    exact (h _ _ ((fixed_iff hs O _).mpr ((Signed.ofReal hs xs).apply_symm_apply O))).symm

theorem cycles_single (hs : RowType C s 0) (R : RealClasses C xs) (n : ℤ) :
    cycles hs xs (single R n) = single (Signed.ofReal hs xs R) n :=
  domLCongr_single _ _ _

/-- Record a weak graded cycle by the signed diagrams of its orbits. -/
def diagrams (hs : RowType C s 0) : GradedCycle C xs →ₗ[ℤ] Cycle :=
  lmapDomain ℤ ℤ (fun O ↦ (fixed hs xs O).val)

theorem diagrams_at (hs : RowType C s 0) (b : GradedCycle C xs) (O : atShape C xs) :
    diagrams hs b (fixed hs xs O).val = b O :=
  mapDomain_apply_of_injective (f := fun v ↦ (fixed hs xs v).val)
    (Subtype.val_injective.comp (fixed hs xs).injective) b O

theorem diagrams_injective (hs : RowType C s 0) :
    Function.Injective (diagrams (xs := xs) hs) :=
  mapDomain_injective (Subtype.val_injective.comp (fixed hs xs).injective)

theorem diagrams_cycles (hs : RowType C s 0) (m : OrbitCycle C xs) :
    diagrams hs (cycles hs xs m) = RealClasses.encode m := by
  have h : (fun O ↦ (fixed hs xs O).val) ∘ Signed.ofReal hs xs =
      RealClasses.label (C := C) (xs := xs) := by
    funext R
    simp only [Function.comp_apply,Signed.ofReal,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  rw [diagrams,lmapDomain_apply,cycles,domLCongr_apply,domCongr_apply,
    equivMapDomain_eq_mapDomain,← mapDomain_comp,h]
  rfl

theorem encode_symm (hs : RowType C s 0) (b : GradedCycle C xs) :
    RealClasses.encode ((cycles hs xs).symm b) = diagrams hs b := by
  rw [← diagrams_cycles hs,LinearEquiv.apply_symm_apply]

theorem diagrams_over (hs : RowType C s 0) (b : GradedCycle C xs) :
    Over s xs C.gradingSignature (diagrams hs b) := by
  rw [← encode_symm hs]
  exact RealClasses.encode_over hs _

end KS

end BMSZ.Cayley

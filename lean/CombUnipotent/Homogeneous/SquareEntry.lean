import CombUnipotent.Homogeneous.AdmissibleEntryLine

/-! # Recognizing a genuine rank one quotient by the square test -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

variable (A : Stabilizer.Entry (Stabilizer.groupAt s O) (Stabilizer.coordinates s))

/-- The test uses every curve with the prescribed projected derivative. -/
def EntrySquare (s : Cover G C) (O : OrbitRanks V xs)
    (A : Stabilizer.Entry (Stabilizer.groupAt s O) (Stabilizer.coordinates s)) : Prop :=
  ∀ p ∈ central C (O.matrix A.base), ∀ k (h : Curve s (O.matrix A.base) p k),
    Variation (fun z ↦ (A.action ⟨k z,s.compact _,h.central z⟩)^2)
      (tr (ad p) (central C (O.matrix A.base)) • 1)

def squareSpace (hg : GenuineFibre s O A.base A.action) (h : EntrySquare s O A) :
    AdmissibleSpace s (O.matrix A.base) A.space where
  rep := matrixTwist hs hg
  algebraic := matrixTwist_regular hs hg A.regular
  square p hp k hk := by
    have he : (fun z ↦ ((s.vacuum (k z))⁻¹ ^ 2) •
        (matrixTwist hs hg ⟨s.rep (k z),s.compact _,hk.central z⟩)^2) =
        fun z ↦ (A.action ⟨k z,s.compact _,hk.central z⟩)^2 :=
      funext fun z ↦ matrixTwist_square hs hg ⟨k z,s.compact _,hk.central z⟩
    rw [he]
    exact h p hp k hk

include hs hb in
theorem square_entry_line (hx : O.matrix A.base ∈ C.p) (hn : finrank ℂ A.space = 1)
    (hg : GenuineFibre s O A.base A.action) (h : EntrySquare s O A) :
    ∃ e : Cycle.Datum s (O.matrix A.base), A = Stabilizer.entry (Stabilizer.line_regular e) := by
  let R := squareSpace hs A hg h
  have hy := (O.column A.base A.base.prop).nilpotent
  obtain ⟨e,he,_⟩ := R.line hb hx hy ((R.irreducible_iff hb hx hy).mpr hn)
  refine ⟨e,scalar_entry A e hn ?_⟩
  intro g v
  have hu : s.vacuum g.val * e.action g.val = e.twist (matrixProjection s O A.base g) :=
    unvacuum_at e.twist (Stabilizer.central_at g)
  have hf := he (matrixProjection s O A.base g) v
  change matrixTwist hs hg (matrixProjection s O A.base g) v = _ at hf
  rw [matrixTwist_apply,LinearMap.smul_apply,← hu,mul_smul] at hf
  exact smul_right_injective _ (char_nonzero s.vacuum g.val) hf

end BMSZ.Homogeneous

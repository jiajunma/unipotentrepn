import CombUnipotent.Theory.MixedBoundProjectedBound

/-! # The zero set is precisely the complex support of the graded quotient -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ} (a : Fin r → Coordinate B.V) (n : ℕ)


abbrev graded_module :=
  (filtration B).Gr ⧸ graded_ideal B I.asIdeal

def evaluation (y : Coordinate B.V → ℂ) : PrimeSpectrum (Poly B.V) :=
  ⟨RingHom.ker (eval y),RingHom.ker_isPrime (eval y)⟩

theorem annihilates_iff (p : Poly B.V) :
    p ∈ Module.annihilator (Poly B.V) (graded_module B I) ↔ observed B I p = 0 := by
  let G := graded_ideal B I.asIdeal
  constructor
  · intro hp
    exact Module.mem_annihilator.mp hp (G.mkQ (identity_symbol B))
  intro hp
  apply Module.mem_annihilator.mpr
  intro z
  obtain ⟨y,rfl⟩ := G.mkQ_surjective z
  have hy := generates_all B (Submodule.span (Poly B.V) {identity_symbol B})
    (Submodule.subset_span (Set.mem_singleton _)) y
  obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [← map_smul,smul_comm p,map_smul]
  exact (congrArg (q • ·) (show G.mkQ (p • identity_symbol B) = 0 from hp)).trans (smul_zero _)

theorem support_iff (y : Coordinate B.V → ℂ) :
    evaluation B y ∈ Module.support (Poly B.V) (graded_module B I) ↔ y ∈ zeroes B I := by
  constructor
  · intro h p hp
    exact RingHom.mem_ker.mp
      (Module.annihilator_le_of_mem_support h ((annihilates_iff B I p).mpr hp))
  intro h
  let G := graded_ideal B I.asIdeal
  refine Module.mem_support_iff_exists_annihilator.mpr
    ⟨G.mkQ (identity_symbol B),fun p hp ↦ ?_⟩
  exact RingHom.mem_ker.mpr (h p ((Submodule.mem_annihilator_span_singleton _ _).mp hp))

end BMSZ.Theory.MixedBound

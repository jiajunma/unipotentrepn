import CombUnipotent.Theory.JAMSSectionDescent

/-! # The type A parameter forced by a finite subquotient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Theory.UnitaryLift BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS.TrivialWeight

theorem linear_finite_section_zero {n : ℕ} {xs : DualPart} (hs : xs.sum = n) (hp : ∀ i ∈ xs, 0 < i)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d : Family.linear.U n →ₐ[ℂ] Module.End
    ℂ V} (hk : Killed (linearValues xs) d) {W : Type} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    [FiniteDimensional ℂ W] {e : Family.linear.U n →ₐ[ℂ] Module.End ℂ W} (he : LieSubquotient d e)
    :
    ∀ x : Family.linear.Lie n, e (ι ℂ x) = 0 := by
  have hke := killed_subquotient hk he
  have hl := (finite_piece_iff hs hp hke).mp (finite_piece_top e)
  exact (single_row_killed_iff hs hl e).mp hke

theorem linear_finite_section_zero_source {n : ℕ} {xs : DualPart} (hs : xs.sum = n) (hp : ∀ i ∈ xs,
    0 < i) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d : Family.linear.U n →ₐ[ℂ]
    Module.End ℂ V} (hk : Killed (linearValues xs) d) {W : Type} [AddCommGroup W] [Module ℂ W]
    [Nontrivial W] [FiniteDimensional ℂ W] {e : Family.linear.U n →ₐ[ℂ] Module.End ℂ W} (he :
    LieSubquotient d e) :
    ∀ x : Family.linear.Lie n, d (ι ℂ x) = 0 := by
  have hke := killed_subquotient hk he
  have hl := (finite_piece_iff hs hp hke).mp (finite_piece_top e)
  exact (single_row_killed_iff hs hl d).mp hk

theorem linear_nonzero_section_infinite {n : ℕ} {xs : DualPart} (hs : xs.sum = n) (hp : ∀ i ∈ xs, 0
    < i) {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d : Family.linear.U n →ₐ[ℂ]
    Module.End ℂ V} (hk : Killed (linearValues xs) d) {W : Type} [AddCommGroup W] [Module ℂ W]
    [Nontrivial W] {e : Family.linear.U n →ₐ[ℂ] Module.End ℂ W} (he : LieSubquotient d e) (hl : 2 ≤
    xs.length) :
    ¬ FiniteDimensional ℂ W := by
  intro hf
  letI : FiniteDimensional ℂ W := hf
  have hke := killed_subquotient hk he
  have hsmall := (finite_piece_iff hs hp hke).mp (finite_piece_top e)
  omega

theorem linear_piece_subquotient {n : ℕ} {xs : DualPart} (hs : xs.sum = n) (hp : ∀ i ∈ xs, 0 < i)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d : Family.linear.U n →ₐ[ℂ] Module.End
    ℂ V} (hk : Killed (linearValues xs) d) (hf : FinitePiece d) :
    FiniteLieSubquotient d := by
  exact section_line_converse hs hk ((finite_piece_iff hs hp hk).mp hf)

theorem linear_subquotient_iff {n : ℕ} {xs : DualPart} (hs : xs.sum = n) (hp : ∀ i ∈ xs, 0 < i) {V
    : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ
    V} (hk : Killed (linearValues xs) d) :
    FiniteLieSubquotient d ↔ xs.length ≤ 1 := by
  refine ⟨?_, section_line_converse hs hk⟩
  rintro ⟨W, hadd, hmod, hn, hf, e, he⟩
  letI : AddCommGroup W := hadd
  letI : Module ℂ W := hmod
  letI : Nontrivial W := hn
  letI : FiniteDimensional ℂ W := hf
  have hke := killed_subquotient hk he
  exact (finite_piece_iff hs hp hke).mp (finite_piece_top e)

theorem subquotient_killed_surjection {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} {l : List ℤ} (hk : Killed l d) (q : V →ₗ[ℂ] W) (hq : Function.Surjective q) (hi
    : ∀ x : f.Lie n, ∀ v, q (d (ι ℂ x) v) = e (ι ℂ x) (q v)) :
    Killed l e := by exact killed_subquotient hk (section_of_surjective q hq hi)

end BMSZ.Theory.Paper.JAMS.Family

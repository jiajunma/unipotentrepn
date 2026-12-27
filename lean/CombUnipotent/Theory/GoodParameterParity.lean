import CombUnipotent.Theory.GoodCoinvariantClassification
import CombUnipotent.MYD.FixedFormCount

/-! # The good-parity central character has a single lift -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

variable {D : LocalData} {S : Stage} {xs : DualPart} {s : Kind}
  (o : OrbitInput xs (root s))

include o in
theorem retained : good xs s = xs :=
  List.filter_eq_self.mpr fun x hx ↦ beq_iff_eq.mpr (o.row_mod x hx)

include o in
theorem no_exception : ¬Exceptional xs s := fun e ↦ e.2.1 ((retained o).symm.trans e.2.2)

/-- In type B the choice of the last sign does not change the dual
nilpotent orbit. This includes the two empty paintings. -/
theorem targetOrbit (p : Paint xs) :
    SquareRoot.orbit p = bvCols xs (root p.kind) := by
  cases p with
  | plain τ _ _ _ =>
    change bvCols xs τ.γ = bvCols xs (root (ordinary τ.γ))
    cases τ.γ <;> rfl
  | symp | orth => rfl

variable (P : Central.Parameters D S) (h : OrbitInput S.rows (root S.sig.kind))

include h in
theorem pfaffian_zero : P.χ P.F.w = 0 := by
  have he (e : S.sig.kind = .D ∨ S.sig.kind = .Dstar) : S.rows.sum % 2 = 0 := by
    have hs := h.dualOrbit.size
    rcases e with e|e <;> rw [e] at hs <;> exact hs
  by_contra hn
  obtain ⟨hk,hs,hg⟩ := (P.split he).mp hn
  have h' := retained h
  rcases hk with e|e <;> rw [e] at h' <;> exact hs (h'.symm.trans hg)

variable [LocalAssumptions D] {H : Type} [Group H] (B : P.F.Action H)
include h

theorem singular : P.ideal = P.left := P.equal (pfaffian_zero P h)

theorem maximal : Maximal (B.Admissible P.χ) P.left :=
  (B.maximal_iff P.duflo P.χ P.left).mpr (singular P h).symm

theorem selected (K : TwoSidedIdeal S.R) :
    Maximal (B.Admissible P.χ) K ↔ K = P.left :=
  (B.maximal_iff P.duflo P.χ K).trans (by rw [← singular P h]; rfl)

theorem chart {T : Tower} {C : Charts T} {z : Signs} (u : Position C S s z)
    (he : S.ideal = P.left) : P.Chart B u where
  ordinary _ := ⟨_,he,maximal P h B⟩
  oriented e := False.elim ((no_exception (u.kind ▸ h : OrbitInput S.rows (root s))) e)

end BMSZ.Theory.GoodParameter

import CombUnipotent.Theory.GoodIntegralOscillatorLadderStrict
import CombUnipotent.Theory.SiegelSplit
import CombUnipotent.Analysis.NativeLinear

/-!
# The real position space of the Rallis oscillator

Use the fixed plane in the doubled group, including the smaller summands in 7.9(d).
Restriction to this plane is injective on the position space. The two possible
real structures on the plane give the two numbers of columns in corrected 7.10.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
open Theory Theory.GoodIntegral Theory.SiegelSeed Orbit Module
open Symplectic Symplectic.Two RootDensity Heisenberg ClassicalSpace CompactFrame
open OscillatorChoice.Rallis.Orbital

variable {S A U R : ClassicalGroup} {l m n k κ : ℕ}
  (d : Diagram S A U R l m n) (h : Appears S.sig A.sig U.sig k κ)

include d in
theorem column_sign : quaternionic R.sig.kind = quaternionic S.sig.kind := by
  have e := (matched_row S.native.matched).square
  erw [d.D₀.howe.ε_eq, d.D₀.howe.d_eq, neg_mul_neg, (matched_row R.native.matched).square] at e
  cases h₁ : quaternionic R.sig.kind <;> cases h₂ : quaternionic S.sig.kind <;>
    first | rfl | norm_num [h₁,h₂] at e

include d h in
theorem quaternionic_columns (hq : quaternionic S.sig.kind) :
    R.sig.p = k ∧ R.sig.p = 2 * (R.sig.p / 2) := by
  have hp : R.sig.p = k := by
    have ht := (h.ambient d.signature).1
    have hd : S.sig.kind.doubled k = 2 * (k : ℝ) := by
      cases hs : S.sig.kind <;> simp [hs, quaternionic, Kind.doubled] at hq ⊢
    rw [hd, Signature.dim, ← (h.ambient d.signature).2] at ht
    exact_mod_cast (show (R.sig.p : ℝ) = k by push_cast at ht; linarith)
  have hm := h.member
  have he := ActualMargins.dim_parity S.sig
  rw [hp]
  refine ⟨rfl, ?_⟩
  cases hs : S.sig.kind <;>
    simp [hs, quaternionic, Positive.Member] at hq hm he <;> omega

include d h in
theorem rallis_plane : Nonempty (Frame R.space) := by
  rw [← split_iff_frame, split_iff_grades R.native.matched]
  refine ⟨(h.ambient d.signature).2, fun hq ↦ ?_⟩
  rw [d.column_sign] at hq
  have := (d.quaternionic_columns h hq).2
  omega

variable {D : Frame R.space} {c : K n}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis c)

theorem plane_rank (D : Frame R.space) : finrank ℂ D.X = R.sig.p :=
  D.grade.finrank_eq.trans (congrArg Prod.fst R.native.matched.signature)

variable {d}

include a in
theorem position_dimension : n = R.sig.p * S.sig.dim := by
  have e := (SiegelDistribution.encode a).finrank_eq
  erw [finrank_linearMap, plane_rank D, S.rank, finrank_pi, Fintype.card_fin] at e
  exact e.symm

/-- The column map takes values in the real form of the complex Hom space. -/
theorem column_real (x : Analysis.Coord n) (v : D.X) :
    S.space.J (column d c x v) = column d c x (D.J v) := by
  have e : R.space.homJ S.space (column d c x) = column d c x :=
    (SiegelDistribution.rotate d.D₀.basis c).fixed (row n x)
  rw [← R.space.homJ_apply_J S.space, e]
  rfl

include a in
theorem position_ext {x y : Analysis.Coord n}
    (he : ∀ v : D.X, column d c x v = column d c y v) : x = y := by
  have hm : (column d c x).comp D.X.subtype = (column d c y).comp D.X.subtype :=
    LinearMap.ext he
  have e := congrArg (SiegelDistribution.encode a) hm
  erw [column_apply, column_apply, SiegelDistribution.encode_decode a x 0,
    SiegelDistribution.encode_decode a y 0] at e
  exact funext fun i ↦ Complex.ofReal_injective (congrFun e i)

include d in
theorem plane_square (D : Frame R.space) :
    JSquare (quaternionic S.sig.kind) D.J := by
  rw [← d.column_sign]
  exact fun v ↦ Subtype.ext (JSquare.of_classical (matched_row R.native.matched).square v.val)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram

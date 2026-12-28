import CombUnipotent.Theory.SiegelFourierSmooth

/-! # Actual powers of the grading determinant in the normalized compact picture -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
open MeasureTheory Diagonal.Forms Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R} (B : ScalarSection u ψ L)
variable (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)

include hc hψ in
theorem inducing (b : u.frame.native.large.comap R.native.K.subtype) :
    Extension.restriction R.native.K.subtype (u.frame.native.char ψ) b = 1 := by
  have h := Extension.on_compact u.frame.native.closed_large continuous_subtypeVal
    (u.frame.native.char_cont hψ.continuous) b
  exact (SiegelCharacter.scalar_is_real _
    (SiegelCharacter.quaternion_real _ (.inl hc) hψ _)).trans
      ((congrArg Complex.ofReal h).trans Complex.ofReal_one)

theorem translate (x : L.X) (a b : R.native.K) :
    B.compact (L.τ (R.native.K.subtype b) x) a = B.compact x (a*b) := by
  rw [← B.translate,← B.translate x (a*b),map_mul,map_mul]
  rfl

include hs hc hk hψ B

theorem eigenfunction (m : ℤ) : ∃ x, ∀ a, B.compact x a = character hc hk F a ^ m := by
  let χ := character hc hk F
  let f : C(R.native.K,ℂ) := ⟨_,cont χ (continuous hc hk F) m⟩
  have hf : f ∈ Set.range B.compact := by
    refine (B.full f).mpr ⟨smooth χ (continuous hc hk F) m,fun b a ↦ ?_⟩
    have he : χ b.val = 1 := (kernel u.frame.native hs hc hk b.val).mp b.prop
    rw [inducing hc hψ,one_mul]
    change χ (b.val * a) ^ m = χ a ^ m
    rw [map_mul,he,one_mul]
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,fun a ↦ DFunLike.congr_fun hx a⟩

theorem exists_weight (D : SiegelRankOne.Compact R L.τ) (m : ℤ) :
    ∃ y, y ≠ 0 ∧ D.alg.Weight m y := by
  obtain ⟨x,hx⟩ := eigenfunction B hs hc hk hψ m
  have he (b : R.native.K) : L.τ (R.native.K.subtype b) x =
      SiegelRankOne.det R b ^ m • x := by
    apply B.inj
    apply ContinuousMap.ext
    intro a
    rw [translate,hx,map_smul,smul_apply,smul_eq_mul,hx,map_mul,mul_zpow,mul_comm]
    rfl
  let y : D.V := ⟨x,D.contains he⟩
  refine ⟨y,?_,(D.weight m y).mpr he⟩
  intro hz
  have h0 : x = 0 := congrArg Subtype.val hz
  have ht := hx 1
  simp [h0] at ht

end BMSZ.Theory.SiegelFourier

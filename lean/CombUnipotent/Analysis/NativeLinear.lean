import CombUnipotent.Analysis.NativeOscillator
import CombUnipotent.Analysis.ConvergentUnit
import CombUnipotent.Theory.GoodIntegralOscillatorPhases

/-!
# The group [s] and the compact characters in JAMS (7.6)

Pass to the matrix group with the pushforward measure. In type M the even
orthogonal block turns the square root of the determinant into a determinant.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory RootDensity ActualExtension Symplectic Heisenberg
open Symplectic.Two Positive.ClassicalRoots

variable (S : ClassicalGroup)

theorem linear_match : Polar.Lie.Matched S.space (linearSource S.sig) := by
  refine ⟨S.native.matched.signature, ?_, ?_⟩
  · rw [S.native.matched.eps]
    cases h : S.sig.kind <;>
      simp [Polar.Lie.sign, Polar.Lie.diagonal, linearSource, Positive.source, h]
  · rw [S.native.matched.d]
    cases h : S.sig.kind <;>
      simp [Polar.Lie.grading, linearSource, Positive.source, h]

/-- The actual matrix quotient, with measures coupled by the covering map. -/
abbrev linearPart : ClassicalGroup :=
  { sig := linearSource S.sig, G := S.H, count := S.native.model.count,
    dg := S.dg.map S.native.cover.proj, haar := S.native.cover.push S.dg,
    H := S.H, V := S.V, space := S.space, matrix := S.matrix,
    native := Native.Extension.linear S.linear_match S.native.native }

theorem linear_kind : S.linearPart.sig.kind ≠ .M := by
  change Positive.source S.sig.kind ≠ .M
  cases h : S.sig.kind <;> simp [Positive.source]

theorem linear_cover : S.linearPart.CoverData :=
  ⟨fun _ ↦ Function.injective_id, fun h ↦ (S.linear_kind h).elim⟩

theorem linear_rep (g : S.G) :
    S.linearPart.native.defining.data.rep (S.native.cover.proj g) =
      S.native.defining.data.rep g := rfl

variable {S} {A U R : ClassicalGroup} {l m n : ℕ}

namespace Diagram
variable (d : Diagram S A U R l m n)

include d

/-- The sum of the two orthogonal dimensions is even, including
the sum of two odd orthogonal dimensions. -/
theorem ambient_even (hs : S.sig.kind = .M ∨ S.sig.kind = .C) : R.sig.kind = .D := by
  have h := d.signature
  have hr : R.sig.kind = .B ∨ R.sig.kind = .D := by
    rcases h.kinds with ⟨e, _⟩ | ⟨e, _⟩
    · exact e
    rw [e, d.src]
    rcases hs with hs | hs <;> simp [hs, Kind.dual]
  rcases hr with hr | hr
  · have hv := A.sig.valid
    have hw := U.sig.valid
    have hx := R.sig.valid
    rcases hs with hs | hs <;>
      simp only [hr, d.src, d.tgt, hs, Kind.dual, Valid, h.left, h.right] at hv hw hx <;> omega
  exact hr

theorem linear_dual : S.linearPart.sig.kind = R.sig.kind.dual := by
  change Positive.source S.sig.kind = _
  by_cases hs : S.sig.kind = .M ∨ S.sig.kind = .C
  · rw [d.ambient_even hs]
    rcases hs with h | h <;> simp [h, Positive.source, Kind.dual]
  have hr := Fock.matching_ambient d.signature d.src d.tgt
  rcases hr with h | ⟨h, e⟩ | ⟨_, e⟩
  · rw [← h, Positive.source, ite_eq_right (fun e ↦ hs (Or.inl e))]
  · have hA : A.sig.kind = .M := d.mp.mp h
    rw [d.src, e, Kind.dual] at hA
    contradiction
  exact (hs (Or.inl e)).elim

/-- Equality of the vacuum characters over the entire compact subgroup. -/
theorem linear_zeta (s : S.CoverData) (r : R.CoverData) (x : R.G) (g : S.G)
    (hg : g ∈ Kernel.compact S.native.defining.data.rep) :
    zeta r.standard.line S.linear_cover.standard.line x (S.native.cover.proj g) =
      zeta r.standard.line s.standard.line x g := by
  have ht : S.native.cover.proj g ∈ Kernel.compact S.linearPart.native.defining.data.rep := hg
  have hd : gradeDet S.linearPart.native.defining (S.native.cover.proj g) =
      gradeDet S.native.defining g := rfl
  have hk : S.linearPart.sig.kind = Positive.source S.sig.kind := rfl
  unfold zeta
  congr 1
  by_cases hm : S.sig.kind = .M
  · have hv := R.sig.valid
    rw [d.ambient_even (Or.inl hm), Valid] at hv
    have he : imbalance R.sig = 2 * (imbalance R.sig / 2) := by unfold imbalance; omega
    have hc : S.linearPart.sig.kind = .C := by rw [hk, Positive.source, ite_eq_left hm]
    rw [S.linear_cover.standard.line.det (Or.inl hc) _ ht, hd,
      ← s.standard.line.square hm g hg, hc, hm]
    change (s.standard.line.value g ^ (2 : ℕ)) ^ (imbalance R.sig / 2) =
      s.standard.line.value g ^ imbalance R.sig
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, ← he]
  rw [hk, Positive.source, ite_eq_right hm]
  by_cases h : S.sig.kind = .C ∨ S.sig.kind = .Dstar
  · have e : S.linearPart.sig.kind = S.sig.kind := by rw [hk, Positive.source, ite_eq_right hm]
    rw [S.linear_cover.standard.line.det (e.symm ▸ h) _ ht, hd, s.standard.line.det h g hg]
  · have hn : ¬unitaryGrade S.sig.kind := by
      rintro (e | e | e)
      · exact h (Or.inl e)
      · exact hm e
      · exact h (Or.inr e)
    rw [exponent_zero hn, zpow_zero, zpow_zero]

end Diagram
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

import CombUnipotent.Howe.PrescribedBound

/-!
# Every power has dense range on the original smooth vectors

Restrict to a finite compact subrepresentation. On that
subrepresentation a power is an injective endomorphism,
so its range contains the given compact finite vector.
-/

noncomputable section
namespace BMSZ.Howe.Prescribed
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open Theta Filter Topology RallisRange.SourceNorms
open scoped Classical InnerProductSpace ComplexConjugate

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable {p : Seminorm ℂ E} (hp : Continuous p) (hf : HasForm p)
  (hi : ∀ x, p x = 0 → x = 0) (hk : ∀ (k : S.native.K) x, p (π k.val x) = p x)
  (a : CasselmanWallach d π)

include a hp hf hi hk in
theorem power_injective (n : ℕ) : Function.Injective ⇑(elliptic d A w ^ n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h := word_le d A w hp hf hi hk a [] x n (Nat.zero_le _)
  rw [hx,map_zero] at h
  exact hi x (le_antisymm h (apply_nonneg _ _))

include a in
theorem power_preserves {W : Submodule ℂ E} (hW : FiniteDimensional ℂ W)
    (h : CompactJet.Stable S.native.K.subtype π W) (n : ℕ) {x : E} (hx : x ∈ W) :
    (elliptic d A w ^ n) x ∈ W := by
  have := a.poly
  have := a.separated
  have hD := CompactJet.preserves A w a W.isClosed_of_finiteDimensional h
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,elliptic_apply]
    exact W.sub_mem ih (W.sum_mem fun i _ ↦ hD i _ (hD i _ ih))

include a hp hf hi hk

theorem finite_range (n : ℕ) (x : E) (hx : x ∈ finiteSpace S.native.K.subtype π) :
    x ∈ Set.range ⇑(elliptic d A w ^ n) := by
  obtain ⟨W,hW,hw,he⟩ := CompactJet.stable_finite S.native.K.subtype π {⟨x,hx⟩}
  have hx' : x ∈ W := he ⟨x,hx⟩ (Finset.mem_singleton_self _)
  let T := (elliptic d A w ^ n).restrict
    (show ∀ z ∈ W, (elliptic d A w ^ n) z ∈ W from
      fun z hz ↦ power_preserves d A w a hW hw n hz)
  have ht : Function.Injective T := fun u v e ↦ Subtype.ext
    (power_injective d A w hp hf hi hk a n (congrArg Subtype.val e))
  obtain ⟨u,hu⟩ := LinearMap.injective_iff_surjective.mp ht ⟨x,hx'⟩
  exact ⟨u.val,congrArg Subtype.val hu⟩

theorem power_dense (n : ℕ) : DenseRange ⇑(elliptic d A w ^ n) := by
  apply Dense.mono _ a.compact_dense
  exact fun x hx ↦ finite_range d A w hp hf hi hk a n x hx

end BMSZ.Howe.Prescribed

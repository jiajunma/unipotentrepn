import CombUnipotent.Howe.CharacterTraces
import CombUnipotent.Howe.CharacterSeries
import CombUnipotent.Theory.DistributionProject

/-! # Outside multiplicity and the irreducible block with explicit trace laws -/

noncomputable section
namespace BMSZ.Theory.CharacterSpace
open scoped Classical
open UnitaryLift (ShortExact)
open Langlands (pull)

variable {G I : Type} [Group G] {A : CharacterSpace G} {X : Action G}

/-- Extend values on simple characters linearly. The choice off their span
has no role on an object with a composition series. -/
def onSimple {E : Type} [AddCommGroup E] [Module ℂ E] (s : A.Spectrum → E) :
    (A.test →ₗ[ℂ] ℂ) →ₗ[ℂ] E :=
  (Finsupp.linearCombination ℂ s).comp
    (Finsupp.linearCombination ℂ (fun x : A.Spectrum ↦ x.val)).leftInverse

theorem onSimple_apply {E : Type} [AddCommGroup E] [Module ℂ E] (s : A.Spectrum → E)
    (a : A.Additive) (i : A.Independent) (c : A.ClosedUnderSubobjects)
    (hx : X ∈ A.cw) (hs : X.Simple) :
    onSimple s (A.trace X) = s ⟨A.trace X, X, hx, hs, rfl⟩ := by
  let x : A.Spectrum := ⟨A.trace X, X, hx, hs, rfl⟩
  let T := Finsupp.linearCombination ℂ (fun y : A.Spectrum ↦ y.val)
  have v : Function.Injective T := independent_spectrum a i c
  have h : T (Finsupp.single x 1) = A.trace X := by
    change T (Finsupp.single x 1) = x.val
    simp only [T, Finsupp.linearCombination_single, one_smul]
  change Finsupp.linearCombination ℂ s (T.leftInverse (A.trace X)) = s x
  rw [← h, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr v),
    Finsupp.linearCombination_single, one_smul]

namespace Block
variable (b : A.Block I)

/-- Count each simple trace outside this block once, with its multiplicity. -/
def outsideMultiplicity : (A.test →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
  onSimple (fun x : A.Spectrum ↦ if ∃ j, A.trace (b.π j) = x.val then (0 : ℂ) else 1)

/-- Keep the specified simple traces and kill the other simple traces. -/
def blockProjection : (A.test →ₗ[ℂ] ℂ) →ₗ[ℂ] (A.test →ₗ[ℂ] ℂ) :=
  onSimple (fun x : A.Spectrum ↦ if ∃ j, A.trace (b.π j) = x.val then x.val else 0)

variable (a : A.Additive) (i : A.Independent) (c : A.ClosedUnderSubobjects)

section
include a i c

theorem outsideMultiplicity_simple (hx : X ∈ A.cw) (hs : X.Simple) :
    b.outsideMultiplicity (A.trace X) =
      if ∃ j, A.trace (b.π j) = A.trace X then 0 else 1 := by
  exact onSimple_apply _ a i c hx hs

theorem outsideMultiplicity_expand (w : I →₀ ℂ) :
    b.outsideMultiplicity (b.expand w) = 0 := by
  simp only [expand, Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply,
    map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro j _
  rw [b.outsideMultiplicity_simple a i c (b.member j) (b.simple j),
    ite_eq_left ⟨j, rfl⟩, smul_zero]

/-- A single length suffices. A zero count gives an actual filtration
with each quotient transported to the chosen representative. -/
theorem outsideMultiplicity_length {Y : Action A.category.G} (hy : Y ∈ A.cw)
    (r : GoodCoinvariant.Length A.category Y) :
    ∃ n : ℕ, b.outsideMultiplicity (A.trace Y) = n ∧
      (n = 0 → ∃ w, A.Filtration b.π Y w) := by
  induction r with
  | zero hz =>
    exact ⟨0, by rw [a.1 _ hy hz, map_zero, Nat.cast_zero], fun _ ↦ ⟨_, .zero hy hz⟩⟩
  | @step U V W hu hv hw e hs _ ih =>
    obtain ⟨n, hn, z⟩ := ih hu
    rw [a.2 _ hu _ hv _ hw e, map_add, hn, b.outsideMultiplicity_simple a i c hw hs]
    split
    · rename_i h
      obtain ⟨j, hj⟩ := h
      refine ⟨n, add_zero _, fun he ↦ ?_⟩
      obtain ⟨m, hm⟩ := z he
      obtain ⟨p⟩ := match_of_independent i hw (b.member j) hs (b.simple j) hj.symm
      exact ⟨_, .step j hm hv (b.member j) (e.across (.refl _) p)⟩
    exact ⟨n + 1, by simp, fun h ↦ (Nat.succ_ne_zero n h).elim⟩

/-- In particular the coefficients of a complex character expansion
are the actual nonnegative integral multiplicities. -/
theorem filtration_of_trace (r : GoodCoinvariant.Length A.category X) (hx : X ∈ A.cw)
    {v : I →₀ ℂ} (h : A.trace X = b.expand v) :
    ∃ w, A.Filtration b.π X w ∧ complexify w = v := by
  obtain ⟨n, hn, z⟩ := b.outsideMultiplicity_length a i c hx r
  rw [h, b.outsideMultiplicity_expand a i c, eq_comm, Nat.cast_eq_zero] at hn
  obtain ⟨w, hw⟩ := z hn
  have inj : Function.Injective b.expand := i I b.π b.member b.simple b.separate
  exact ⟨w, hw, inj ((trace_of_filtration a hw).symm.trans h)⟩

theorem match_of_trace (r : GoodCoinvariant.Length A.category X) (hx : X ∈ A.cw)
    (j : I) (h : A.trace X = A.trace (b.π j)) : Nonempty (Action.Match (b.π j) X) := by
  have e : A.trace X = b.expand (Finsupp.single j 1) := by rw [b.single, one_smul, h]
  obtain ⟨w, hw, he⟩ := b.filtration_of_trace a i c r hx e
  refine hw.matched ?_
  ext k
  have hk := DFunLike.congr_fun he k
  by_cases hh : j = k
  · subst k
    simpa [complexify_apply] using hk
  simpa [complexify_apply, hh] using hk

/-- A projection along a *given* filtration requires no length theorem. -/
theorem project_filtered (f : G →* G) (onto : Function.Surjective f)
    (stable : ∀ U ∈ A.cw, pull f U ∈ A.cw) (dis : b.DisjointPull f)
    {V W : Action G} {w : I →₀ ℕ} (v : V ∈ A.cw)
    (r : A.Filtration b.π W w) (u : ShortExact (pull f W) V W) :
    b.blockProjection (A.trace V) = A.trace W := by
  refine b.select_filtered a f stable b.blockProjection ?_ ?_ v r u
  · intro j
    unfold blockProjection
    rw [onSimple_apply _ a i c (b.member j) (b.simple j)]
    exact ite_eq_left ⟨j, rfl⟩
  intro j
  have y := stable _ (b.member j)
  have s := simplePull f onto (b.simple j)
  unfold blockProjection
  rw [onSimple_apply _ a i c y s]
  apply ite_eq_right
  rintro ⟨k, he⟩
  exact dis k j (match_of_independent i (b.member k) y (b.simple k) s he)

end
/-- The infinitesimal block is exact. Both end counts are natural
numbers whose sum is the zero count of the middle term. -/
def chartOfTraces (a : A.Additive) (i : A.Independent)
    (k : FinePure.Category A) (len : A.category.FiniteLength) :
    b.Chart where
  objects := {Y | Y ∈ A.cw ∧ b.outsideMultiplicity (A.trace Y) = 0}
  cw _ y := y.1
  exact {U V W} e h := by
    have hu := k.closed e h.1
    have hw := k.quotient e h.1
    obtain ⟨n, hn, _⟩ := b.outsideMultiplicity_length a i k.closed hu (len U hu)
    obtain ⟨m, hm, _⟩ := b.outsideMultiplicity_length a i k.closed hw (len W hw)
    have H := h.2
    rw [a.2 _ hu _ h.1 _ hw e, map_add, hn, hm, ← Nat.cast_add,
      Nat.cast_eq_zero, Nat.add_eq_zero_iff] at H
    exact ⟨⟨hu, hn.trans (by simp [H.1])⟩, hw, hm.trans (by simp [H.2])⟩
  label Y h hs := by
    have H := h.2
    rw [b.outsideMultiplicity_simple a i k.closed h.1 hs] at H
    split at H
    · rename_i h'
      obtain ⟨j, hj⟩ := h'
      exact ⟨j, match_of_independent i h.1 (b.member j) hs (b.simple j) hj.symm⟩
    exact (one_ne_zero H).elim

end Block
end BMSZ.Theory.CharacterSpace

import CombUnipotent.Analysis.ThetaCompatible
import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationQuotient

/-!
# Removing the source character restriction

The kernel of a standard defining cover has order at most two. Average
its action twisted by the vacuum character. The resulting summand is
a Hausdorff quotient of the original representation.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open BMSZ.Analysis.SectionTen.Moment Cycle.Stabilizer.FamilyBounds
open Symplectic Heisenberg QuotientDual
attribute [local instance] polynormable_quotient first_quotient

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}

/-- Include the linear case by allowing the chosen element to be the identity. -/
structure Deck (A : ClassicalGroup) where
  k : A.native.K
  kernel : A.native.cover.proj k.val = 1
  square : k * k = 1
  cases : ∀ y : A.native.K, A.native.cover.proj y.val = 1 → y = 1 ∨ y = k

theorem deck_exists (d : A.CoverData) : Nonempty (Deck A) := by
  by_cases h : ∃ k : A.native.K, A.native.cover.proj k.val = 1 ∧ k ≠ 1
  · obtain ⟨k,hk,hn⟩ := h
    have cases (y : A.native.K) (hy : A.native.cover.proj y.val = 1) : y = 1 ∨ y = k := by
      by_cases he : y = 1
      · exact Or.inl he
      exact Or.inr (Subtype.ext (d.other hy hk (fun e ↦ he (Subtype.ext e))
        (fun e ↦ hn (Subtype.ext e))))
    refine ⟨k, hk, ?_, cases⟩
    have hi := (cases k⁻¹ (by rw [Subgroup.coe_inv, map_inv, hk, inv_one])).resolve_left
      (fun he ↦ hn (inv_eq_one.mp he))
    exact inv_eq_iff_mul_eq_one.mp hi
  exact ⟨1, map_one _, one_mul _, fun y hy ↦ Or.inl (by_contra fun hn ↦ h ⟨y,hy,hn⟩)⟩

variable (z : Deck A)

/-- An element inducing the identity on phase space acts by its vacuum scalar
on the entire Schwartz space. -/
theorem deck_action (u : Model P.dim) :
    (P.ω.atPoint (1,z.k.val)).op u = P.sourceCharacter z.k • u := by
  have hk : A.native.defining.data.rep z.k.val = 1 := by
    change A.matrix.rep (A.native.cover.proj z.k.val) = _
    rw [z.kernel, map_one]
    rfl
  have hs (a : Point P.dim) :
      (P.ω.atPoint (1,z.k.val)).sym a = (P.ω.atPoint 1).sym a := by
    obtain ⟨x,t,rfl⟩ := point_surj a
    rw [P.model.implements, P.model.implements]
    simp only [Prod.fst_one, Prod.snd_one, hk, map_one]
  obtain ⟨c,_,hc⟩ := (P.ω.atPoint (1,z.k.val)).projective (P.ω.atPoint 1) hs
  have he : c = P.sourceCharacter z.k := by
    apply smul_left_injective ℂ (Heisenberg.vector_nonzero P.dim)
    change c • Vacuum.vector P.dim = P.sourceCharacter z.k • Vacuum.vector P.dim
    rw [← P.character_action, hc, P.ω.one]
  rw [hc, P.ω.one, he]

variable [PolynormableSpace ℂ E]

def deckAverage (π : A.G →* (E →L[ℂ] E)) (z : Deck A) : E →L[ℂ] E :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ E + P.sourceCharacter z.k • π z.k.val)

theorem deckAverage_apply (x : E) : P.deckAverage π z x =
    (2 : ℂ)⁻¹ • (x + P.sourceCharacter z.k • π z.k.val x) := rfl

theorem deck_invariant (x : E) :
    P.deckAverage π z (P.sourceCharacter z.k • π z.k.val x) = P.deckAverage π z x := by
  have h₁ : π z.k.val (π z.k.val x) = x := by
    change (π z.k.val * π z.k.val) x = _
    rw [← map_mul, ← Subgroup.coe_mul, z.square, Subgroup.coe_one, map_one]
    rfl
  rw [deckAverage_apply, map_smul, h₁, smul_smul, ← map_mul, z.square, map_one,
    one_smul, add_comm, deckAverage_apply]

theorem deck_commutes (g : A.G) (x : E) : P.deckAverage π z (π g x) = π g (P.deckAverage π z x) := by
  have hc : g * z.k.val = z.k.val * g :=
    mul_inv_eq_iff_eq_mul.mp (P.source.central z.kernel g)
  have he : π z.k.val (π g x) = π g (π z.k.val x) := by
    change (π z.k.val * π g) x = (π g * π z.k.val) x
    rw [← map_mul, ← map_mul, hc]
  rw [deckAverage_apply, deckAverage_apply, map_smul, map_add, map_smul, he]

theorem deck_reduction [T2Space E] (a : CasselmanWallach P.source π) :
    ∃ (ρ : A.G →* ((E ⧸ (P.deckAverage π z).ker) →L[ℂ] (E ⧸ (P.deckAverage π z).ker)))
      (s : (E ⧸ (P.deckAverage π z).ker) →L[ℂ] E),
      CasselmanWallach P.source ρ ∧ P.Compatible ρ ∧ (∀ g y, s (ρ g y) = π g (s y)) ∧
      ∀ x, s ((P.deckAverage π z).ker.mkQL x) = P.deckAverage π z x := by
  let e := P.deckAverage π z
  have := a.count
  have : IsClosed (e.ker : Set E) := e.isClosed_ker
  have ht : @CompleteSpace (E ⧸ e.ker) (IsTopologicalAddGroup.rightUniformSpace _) := by
    let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    have := a.complete
    exact QuotientAddGroup.completeSpace_right _ e.ker.toAddSubgroup
  have hN (g : A.G) (x : E) (hx : x ∈ e.ker) : π g x ∈ e.ker := by
    apply LinearMap.mem_ker.mpr
    change P.deckAverage π z (π g x) = 0
    rw [P.deck_commutes, show P.deckAverage π z x = 0 from hx, map_zero]
  let ρ := Globalization.quotient π e.ker hN
  let s := e.ker.liftQL e le_rfl
  refine ⟨ρ, s, a.descend e.ker.mkQL e.ker.isOpenMap_mkQ e.ker.mkQ_surjective
    (fun _ _ ↦ rfl) ht, ?_, ?_, fun _ ↦ rfl⟩
  · intro k hk y
    obtain ⟨x,rfl⟩ := e.ker.mkQ_surjective y
    rcases z.cases k hk with rfl | rfl
    · rw [map_one, Subgroup.coe_one, map_one, one_smul]
      rfl
    change P.sourceCharacter z.k • e.ker.mkQ (π z.k.val x) = e.ker.mkQ x
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact LinearMap.mem_ker.mpr ((map_sub e _ _).trans (sub_eq_zero.mpr (P.deck_invariant z x)))
  intro g y
  obtain ⟨x,rfl⟩ := e.ker.mkQ_surjective y
  exact P.deck_commutes z g x

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

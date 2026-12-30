import CombUnipotent.Howe.ClosedImages
import CombUnipotent.Analysis.NativeSmoothChains
import CombUnipotent.Analysis.NativeTwistDual
import CombUnipotent.Theory.ActionPullback

/-! # Projection and sign tests for restriction of a smooth action -/

namespace BMSZ.Howe.SmoothTower.Restriction
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory BMSZ.Theory.InducedUnitary BMSZ.Howe.Scale
open BMSZ.Analysis.Symplectic
open scoped Classical

/-- A strict inclusion with equal first images is strict on the vertical kernels. -/
theorem strict_coordinates {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {M N : Submodule ℂ (E × F)} (h : M < N)
    (e : M.map (LinearMap.fst ℂ E F) = N.map (LinearMap.fst ℂ E F)) :
  M.comap (LinearMap.inr ℂ E F) < N.comap (LinearMap.inr ℂ E F) := by
  refine lt_of_le_not_ge ?_ ?_
  · intro x hx
    exact h.le hx
  · intro hk
    apply h.not_ge
    intro p hp
    have hp1 : p.1 ∈ M.map (LinearMap.fst ℂ E F) := by
      rw [e]
      exact Submodule.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨z, hzM, hz⟩ := Submodule.mem_map.mp hp1
    change z.1 = p.1 at hz
    have hpzN : p - z ∈ N := N.sub_mem hp (h.le hzM)
    have hpeq : p - z = LinearMap.inr ℂ E F (p.2 - z.2) := by
      apply Prod.ext
      · exact sub_eq_zero.mpr hz.symm
      · rfl
    have hmemN : p.2 - z.2 ∈ N.comap (LinearMap.inr ℂ E F) := by
      change LinearMap.inr ℂ E F (p.2 - z.2) ∈ N
      rw [← hpeq]
      exact hpzN
    have hmemM := hk hmemN
    change LinearMap.inr ℂ E F (p.2 - z.2) ∈ M at hmemM
    rw [← hpeq] at hmemM
    simpa only [sub_add_cancel] using M.add_mem hmemM hzM

/-- Pull back both lexicographic well-founded relations. -/
theorem chains_of_coordinates {α β γ : Type} [PartialOrder α] [PartialOrder β] [PartialOrder γ]
    (f : α → β) (k : α → γ)
    (step : ∀ {M N}, M < N → f M < f N ∨ f M = f N ∧ k M < k N)
    (a : WellFounded ((· > ·) : β → _ → Prop)) (b : WellFounded ((· > ·) : γ → _ → Prop))
    (c : WellFounded ((· < ·) : β → _ → Prop)) (d : WellFounded ((· < ·) : γ → _ → Prop)) :
  WellFounded ((· > ·) : α → _ → Prop) ∧ WellFounded ((· < ·) : α → _ → Prop) := by
  constructor
  · apply (InvImage.wf (fun M ↦ (f M, k M)) (a.prod_lex b)).mono
    intro N M hmn
    apply Prod.lex_def.mpr
    exact (step hmn).imp_right fun h ↦ ⟨h.1.symm, h.2⟩
  · apply (InvImage.wf (fun M ↦ (f M, k M)) (c.prod_lex d)).mono
    intro N M hmn
    apply Prod.lex_def.mpr
    exact step hmn

/-- A smooth closed invariant relation has closed projection to a CW factor. -/
theorem first_projection_closed {A : ClassicalGroup} {d : A.CoverData} {X Y : Action A.G}
    (a : CasselmanWallach d (operators X)) (b : SmoothModerate A (operators Y))
    (L : Invariant (paired (operators X) (operators Y))) :
  IsClosed (↑(L.val.map (LinearMap.fst ℂ X.V Y.V)) : Set X.V) := by
  have hpair := paired_smooth a.toSmoothModerate b
  have hres := restricted_smooth hpair L.val L.property.1 L.property.2
  let T := (ContinuousLinearMap.fst ℂ X.V Y.V).comp L.val.subtypeL
  have hclosed : IsClosed (Set.range T) :=
    closed_image d hres a T (fun _ _ => rfl)
  have hset : (↑(L.val.map (LinearMap.fst ℂ X.V Y.V)) : Set X.V) =
      Set.range T := by
    ext x
    constructor
    · intro hx
      change x ∈ L.val.map (LinearMap.fst ℂ X.V Y.V) at hx
      rcases Submodule.mem_map.mp hx with ⟨z, hz, hzx⟩
      refine ⟨⟨z, hz⟩, ?_⟩
      exact hzx
    · rintro ⟨z, hz⟩
      change x ∈ L.val.map (LinearMap.fst ℂ X.V Y.V)
      apply Submodule.mem_map.mpr
      exact ⟨z.val, z.property, hz⟩
  rw [hset]
  exact hclosed

/-- A surjection leaves the lattice of closed invariant subspaces unchanged. -/
theorem surjective_chains {G H : Type} [Group G] [Group H] (i : H →* G)
    (hi : Function.Surjective i) (X : Action G) (ha : ACC (operators X))
    (hd : WellFounded ((· < ·) : Invariant (operators X) → _ → Prop)) :
  ACC (operators (Langlands.pull i X)) ∧
      WellFounded ((· < ·) : Invariant (operators (Langlands.pull i X)) → _ → Prop) := by
  let F : Invariant (operators (Langlands.pull i X)) → Invariant (operators X) :=
    fun M ↦
      ⟨M.1, M.2.1, by
        intro g x hx
        obtain ⟨h, rfl⟩ := hi g
        exact M.2.2 h x hx⟩
  change WellFounded (fun S T : Invariant (operators X) ↦ T < S) at ha
  constructor
  · change WellFounded (fun S T : Invariant (operators (Langlands.pull i X)) ↦ T < S)
    exact (InvImage.wf F ha).mono (fun _ _ h ↦ h)
  · exact (InvImage.wf F hd).mono (fun _ _ h ↦ h)

/-- Both cosets preserve the two relation tests under the sign-twisted action. -/
theorem sign_pair_stable {G H E : Type} [Group G] [Group H] [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (π : G →* (E →L[ℂ] E)) (i : H →* G)
    (ε : G →* ℂ) (hs : ∀ g, ε g = 1 ∨ ε g = -1)
    (hi : i.range = ε.ker) (r : G) (hr : ε r = -1)
    (M : Invariant (π.comp i)) (g : G) (x y : E)
    (hp : x + y ∈ M.val) (hm : π r (x - y) ∈ M.val) :
  π g x + ε g • π g y ∈ M.val ∧ π r (π g x - ε g • π g y) ∈ M.val := by
  have mul_apply (a b : G) (z : E) : π a (π b z) = π (a * b) z := by
    rw [map_mul] <;> rfl
  have even : ∀ a : G, ε a = 1 → ∀ v : E, v ∈ M.val → π a v ∈ M.val := by
    intro a ha v hv
    have har : a ∈ i.range := by
      rw [hi]
      change ε a = 1
      exact ha
    rcases har with ⟨h, hh⟩
    have hv' := M.property.2 h v hv
    change π (i h) v ∈ M.val at hv'
    rw [hh] at hv'
    exact hv'
  have odd : ∀ a : G, ε a = -1 → ∀ v : E, π r v ∈ M.val → π a v ∈ M.val := by
    intro a ha v hv
    have hae : ε a = ε r := ha.trans hr.symm
    have hε : ε (a * r⁻¹) = 1 := by
      rw [map_mul, hae, ← map_mul]
      simp
    have hmem : π (a * r⁻¹) (π r v) ∈ M.val :=
      even (a * r⁻¹) hε (π r v) hv
    have heq : π (a * r⁻¹) (π r v) = π a v := by
      rw [mul_apply]
      simp
    rw [← heq]
    exact hmem
  rcases hs g with hg | hg
  · have hrg : ε (r * g) = -1 := by
      simp [map_mul, hr, hg]
    have h1 : π g (x + y) ∈ M.val := even g hg (x + y) hp
    have h2 : π (r * g) (x - y) ∈ M.val := odd (r * g) hrg (x - y) hm
    constructor
    · rw [hg, one_smul, ← map_add]
      exact h1
    · rw [hg, one_smul, ← map_sub, mul_apply]
      exact h2
  · have hrg : ε (r * g) = 1 := by
      simp [map_mul, hr, hg]
    have h1 : π g (x - y) ∈ M.val := odd g hg (x - y) hm
    have h2 : π (r * g) (x + y) ∈ M.val := even (r * g) hrg (x + y) hp
    constructor
    · rw [hg, neg_smul, one_smul, ← sub_eq_add_neg, ← map_sub]
      exact h1
    · rw [hg, neg_smul, one_smul, sub_neg_eq_add, ← map_add, mul_apply]
      exact h2

/-- A diagonal pair recovers membership in the given subspace. -/
theorem diagonal_test {E : Type} [AddCommGroup E] [Module ℂ E] (M : Submodule ℂ E)
    (T : E →ₗ[ℂ] E) (x : E) :
  (x + x ∈ M ∧ T (x - x) ∈ M) ↔ x ∈ M := by
  constructor
  · rintro ⟨hxx, -⟩
    have h2 : (2 : ℂ) • x ∈ M := by
      rw [two_smul ℂ x]
      exact hxx
    have hx' := M.smul_mem (2 : ℂ)⁻¹ h2
    rw [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) x] at hx'
    exact hx'
  · intro hx
    refine ⟨M.add_mem hx hx, ?_⟩
    rw [sub_self, map_zero]
    exact M.zero_mem

end BMSZ.Howe.SmoothTower.Restriction

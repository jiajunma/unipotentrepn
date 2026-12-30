import CombUnipotent.Howe.RestrictionOrthogonal
import CombUnipotent.Theory.FineCWTransfer

/-! # Exact induction and the two sign coordinates -/

namespace BMSZ.Theory.FineCW
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis (Kind)
open BMSZ.Theory BMSZ.Theory.InducedUnitary BMSZ.Theory.UnitaryLift
open BMSZ.Theory.FineCW BMSZ.Theory.Orthogonal
open BMSZ.Howe.SmoothTower
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images (embedded_chains)
open scoped Classical

/-- Induce the actual maps of a strict short exact sequence in all coset coordinates. -/
theorem induced_exact {G : Type} [Group G] (δ : G →* ℂ)
    {U V W : Action δ.ker} (t : ShortExact U V W) :
  ∃ e : ShortExact (induced δ U) (induced δ V) (induced δ W),
      (∀ x c, e.i x c = t.i (x c)) ∧ (∀ y c, e.q y c = t.q (y c)) := by
  classical
  let j : (Index δ → U.V) →L[ℂ] (Index δ → V.V) :=
    ContinuousLinearMap.pi (fun c : Index δ ↦ t.i.comp (ContinuousLinearMap.proj c))
  let q : (Index δ → V.V) →L[ℂ] (Index δ → W.V) :=
    ContinuousLinearMap.pi (fun c : Index δ ↦ t.q.comp (ContinuousLinearMap.proj c))
  refine ⟨⟨j, q, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro g x
    funext c
    exact t.inc (cocycle δ g c) (x (shift δ g c))
  · intro g y
    funext c
    exact t.proj (cocycle δ g c) (y (shift δ g c))
  · change Topology.IsClosedEmbedding (Pi.map (fun _ : Index δ ↦ ⇑t.i))
    exact Topology.IsClosedEmbedding.piMap (f := fun _ : Index δ ↦ ⇑t.i) (fun _ ↦ t.closed)
  · change IsOpenMap (Pi.map (fun _ : Index δ ↦ ⇑t.q))
    exact IsOpenMap.piMap (f := fun _ : Index δ ↦ ⇑t.q) (fun _ ↦ t.openMap)
      (Filter.Eventually.of_forall fun _ ↦ t.onto)
  · intro y
    choose u hu using (fun c : Index δ ↦ t.onto (y c))
    refine ⟨u, ?_⟩
    funext c
    change t.q (u c) = y c
    exact hu c
  · have h (v : V.V) : t.q v = 0 ↔ ∃ u, t.i u = v := by
      change v ∈ t.q.toLinearMap.ker ↔ v ∈ t.i.toLinearMap.range
      rw [t.exactness]
    ext y
    constructor
    · intro hy
      change q y = 0 at hy
      have hcy (c : Index δ) : t.q (y c) = 0 := by
        have hc := congrFun hy c
        change t.q (y c) = 0 at hc
        exact hc
      choose u hu using (fun c : Index δ ↦ (h (y c)).mp (hcy c))
      refine ⟨u, ?_⟩
      funext c
      change t.i (u c) = y c
      exact hu c
    · rintro ⟨x, hx⟩
      change q y = 0
      rw [← hx]
      funext c
      change t.q (t.i (x c)) = 0
      exact (h (t.i (x c))).mpr ⟨x c, rfl⟩

/-- Induction preserves a closed embedding by taking the map in each coordinate. -/
theorem induced_embedded {G : Type} [Group G] (δ : G →* ℂ)
    {U V : Action δ.ker} (f : U.V →L[ℂ] V.V) (e : U.Intertwines V f)
    (k : Topology.IsClosedEmbedding f) :
  ∃ F : (induced δ U).V →L[ℂ] (induced δ V).V,
      (induced δ U).Intertwines (induced δ V) F ∧ Topology.IsClosedEmbedding F ∧
        ∀ x c, F x c = f (x c) := by
  let F : (Index δ → U.V) →L[ℂ] (Index δ → V.V) :=
    ContinuousLinearMap.pi (fun c : Index δ ↦ f.comp (ContinuousLinearMap.proj c))
  refine ⟨F, ?_, ?_, ?_⟩
  · intro g x
    funext c
    exact e (cocycle δ g c) (x (shift δ g c))
  · exact Topology.IsClosedEmbedding.piMap (f := fun _ : Index δ ↦ ⇑f) (fun _ ↦ k)
  · intro x c
    rfl

/-- Pass both chain conditions to the original action at the identity coordinate. -/
theorem induced_chains {S : Stage} {d : S.toClassicalGroup.CoverData}
    (h : S.sig.kind = .B ∨ S.sig.kind = .D) (Y : Action (SpecialGroup S))
    (a : CasselmanWallach d (operators (induced (FinalTwist.determinant S).val Y))) :
  ACC (operators Y) ∧ WellFounded ((· < ·) : Invariant (operators Y) → _ → Prop) := by
  let δ := (FinalTwist.determinant S).val
  let X := induced δ Y
  have hX := special_chains (S := S) (d := d) (X := X) h a
  exact embedded_chains (X := Langlands.pull (SpecialGroup S).subtype X) (Y := Y)
    (includeOrigin δ Y)
    (fun g y ↦ BMSZ.Theory.FineCW.intertwines δ Y g y)
    ((BMSZ.Theory.FineCW.left δ Y).isClosedEmbedding
      (readOrigin δ Y).continuous (includeOrigin δ Y).continuous)
    hX.1 hX.2

/-- The shift and cocycle give the full action on a sum and a twisted difference. -/
theorem coset_identity {G : Type} [Group G] (δ : G →* ℂ) (sq : ∀ g, δ g * δ g = 1)
    (X : Action G) (g : G) (c : Index δ) (x y : X.V) :
  X.act (sectionAt δ c)⁻¹ (X.act g x + c.val • (δ g • X.act g y)) =
      X.act (cocycle δ g c).val (X.act (sectionAt δ (shift δ g c))⁻¹
        (x + (shift δ g c).val • y)) := by
  have hd : δ g⁻¹ = δ g := by
    calc
      δ g⁻¹ = δ g⁻¹ * (δ g * δ g) := by rw [sq g, mul_one]
      _ = (δ g⁻¹ * δ g) * δ g := by rw [← mul_assoc]
      _ = δ g := by rw [← map_mul, inv_mul_cancel, map_one, one_mul]
  have hshift : (shift δ g c).val = c.val * δ g := by
    change δ g⁻¹ * c.val = c.val * δ g
    rw [hd, mul_comm]
  have hcoc : (cocycle δ g c).val * (sectionAt δ (shift δ g c))⁻¹ =
      (sectionAt δ c)⁻¹ * g := by
    change ((sectionAt δ c)⁻¹ * g * sectionAt δ (shift δ g c)) *
      (sectionAt δ (shift δ g c))⁻¹ = (sectionAt δ c)⁻¹ * g
    rw [mul_inv_cancel_right]
  have hcomp (a b : G) (v : X.V) :
      X.act a (X.act b v) = X.act (a * b) v := by
    rw [map_mul] <;> rfl
  symm
  calc
    X.act (cocycle δ g c).val
        (X.act (sectionAt δ (shift δ g c))⁻¹
          (x + (shift δ g c).val • y)) =
        X.act ((cocycle δ g c).val * (sectionAt δ (shift δ g c))⁻¹)
          (x + (shift δ g c).val • y) := hcomp _ _ _
    _ = X.act ((sectionAt δ c)⁻¹ * g)
          (x + (shift δ g c).val • y) := by rw [hcoc]
    _ = X.act (sectionAt δ c)⁻¹
          (X.act g (x + (shift δ g c).val • y)) := (hcomp _ _ _).symm
    _ = X.act (sectionAt δ c)⁻¹
          (X.act g x + c.val • (δ g • X.act g y)) := by
          apply congrArg (fun z : X.V => X.act (sectionAt δ c)⁻¹ z)
          rw [map_add, map_smul, hshift, mul_smul]

/-- A continuous linear section of the two evaluations, also for a singleton image. -/
theorem two_values_section {G : Type} [Group G] (δ : G →* ℂ) (sq : ∀ g, δ g * δ g = 1)
    (E : Type) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] :
  ∃ S : (Index δ → E) →L[ℂ] E × E, ∀ v (c : Index δ), (S v).1 + c.val • (S v).2 = v c := by
  have hex : ∃ b : Index δ, ∀ c : Index δ, c.val = -1 → c = b := by
    by_cases h : ∃ c : Index δ, c.val = -1
    · obtain ⟨b, hb⟩ := h
      refine ⟨b, ?_⟩
      intro c hc
      exact Subtype.ext (hc.trans hb.symm)
    · refine ⟨origin δ, ?_⟩
      intro c hc
      exact (h ⟨c, hc⟩).elim
  obtain ⟨b, hb⟩ := hex
  let A : (Index δ → E) →L[ℂ] E := ContinuousLinearMap.proj (origin δ)
  let B : (Index δ → E) →L[ℂ] E := ContinuousLinearMap.proj b
  let S : (Index δ → E) →L[ℂ] E × E :=
    (((2 : ℂ)⁻¹) • (A + B)).prod (((2 : ℂ)⁻¹) • (A - B))
  refine ⟨S, ?_⟩
  intro v c
  change (2 : ℂ)⁻¹ • (A v + B v) +
    c.val • ((2 : ℂ)⁻¹ • (A v - B v)) = v c
  obtain ⟨g, hg⟩ := c.property
  have hv := mul_self_eq_one_iff.mp (sq g)
  rw [hg] at hv
  rcases hv with h1 | hneg
  · have hc : c = origin δ := by
      apply Subtype.ext
      exact h1
    have hA : A v = v c := by
      change v (origin δ) = v c
      rw [hc]
    rw [← hA, h1, one_smul, ← smul_add]
    have hsum : (A v + B v) + (A v - B v) = A v + A v := by
      abel
    rw [hsum, ← two_smul ℂ]
    exact inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) _
  · have hc : c = b := hb c hneg
    have hB : B v = v c := by
      change v b = v c
      rw [hc]
    rw [← hB, hneg, neg_one_smul, ← sub_eq_add_neg, ← smul_sub]
    have hdiff : (A v + B v) - (A v - B v) = B v + B v := by
      abel
    rw [hdiff, ← two_smul ℂ]
    exact inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) _

end BMSZ.Theory.FineCW

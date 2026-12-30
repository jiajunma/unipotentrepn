import CombUnipotent.Howe.GeneratedStep
import CombUnipotent.Howe.RealLength
import CombUnipotent.Theory.DistributionTransport
import CombUnipotent.Analysis.NativeRallisSliceImages

/-! # Smooth products, embeddings and maximal cuts -/

namespace BMSZ.Theory.CharacterSpace
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.QuotientDual BMSZ.Analysis.StarExact.Decay
open BMSZ.Theory BMSZ.Theory.InducedUnitary BMSZ.Theory.UnitaryLift
open BMSZ.Howe.SmoothTower BMSZ.Howe.Scale
open scoped Classical

/-- Recover the given source topology from a closed embedding into a smooth object. -/
theorem smooth_embedded {R : ClassicalGroup} {d : R.CoverData}
    {Y X : Action R.G} (h : CasselmanWallach d (operators X))
    (f : Y.V →L[ℂ] X.V) (e : Y.Intertwines X f) (k : Topology.IsClosedEmbedding f) :
  CasselmanWallach d (operators Y) := by
  let N : Invariant (operators X) := ⟨f.toLinearMap.range, range_invariant f e k⟩
  let B := BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.cut X N.val N.prop.2
  let u := LinearEquiv.ofInjective f.toLinearMap k.injective
  have hu : ∀ z : f.toLinearMap.range, f (u.symm z) = Subtype.val z := fun z =>
    congrArg Subtype.val (u.apply_symm_apply z)
  have hp_cont : Continuous (fun z : B.V => u.symm z) := by
    apply k.toIsEmbedding.toIsInducing.continuous_iff.mpr
    change Continuous (fun z : B.V => f (u.symm z))
    have h_eq : (fun z : B.V => f (u.symm z)) = fun z : B.V => Subtype.val z := by
      funext z
      exact hu z
    rw [h_eq]
    exact continuous_subtypeVal
  let p : B.V →L[ℂ] Y.V := ⟨u.symm.toLinearMap, hp_cont⟩
  have hu_cont : Continuous (fun x : Y.V => u x) :=
    f.continuous.subtype_mk (p := fun x : X.V ↦ x ∈ f.toLinearMap.range) (fun x => ⟨x, rfl⟩)
  have hequiv : ∀ g z, p (B.act g z) = Y.act g (p z) := by
    intro g z
    apply k.injective
    calc f (p (B.act g z)) = f (u.symm (B.act g z)) := rfl
      _ = Subtype.val (B.act g z) := hu (B.act g z)
      _ = X.act g (Subtype.val z) := rfl
      _ = X.act g (f (u.symm z)) := congrArg (fun v => X.act g v) (hu z).symm
      _ = f (Y.act g (u.symm z)) := (e g (u.symm z)).symm
      _ = f (Y.act g (p z)) := rfl
  have hsurj : Function.Surjective p := fun y => u.symm.surjective y
  have hopen : IsOpenMap p := by
    intro s hs
    have hset : p '' s = u ⁻¹' s := by
      apply Set.ext
      intro y
      constructor
      · rintro ⟨z, hz, hzy⟩
        show u y ∈ s
        rw [← hzy]
        have hstep : u (p z) = z := by
          show u (u.symm z) = z
          exact u.apply_symm_apply z
        rw [hstep]
        exact hz
      · intro hy
        show ∃ z, z ∈ s ∧ p z = y
        refine ⟨u y, ?_, ?_⟩
        · exact hy
        · show u.symm (u y) = y
          exact u.symm_apply_apply y
    rw [hset]
    exact hu_cont.isOpen_preimage s hs
  exact smooth_quotient (d := d) (X := B) (Y := Y) (smooth_sub N h) ⟨p, hequiv, hsurj, hopen⟩

/-- A product of two smooth objects has finite length on its compact finite vectors. -/
theorem paired_cw {R : ClassicalGroup} {d : R.CoverData} {X Y : Action R.G}
    (a : CasselmanWallach d (operators X)) (b : CasselmanWallach d (operators Y)) :
  CasselmanWallach d (paired (operators X) (operators Y)) := by
  classical
  have h := paired_smooth a.toSmoothModerate b.toSmoothModerate
  have : PolynormableSpace ℂ (X.V × Y.V) := h.poly
  have : T2Space (X.V × Y.V) := h.separated
  obtain ⟨D⟩ := smooth_differential h d
  obtain ⟨L, hL⟩ := a.length
  obtain ⟨M, hM⟩ := b.length
  let u := ContinuousLinearMap.inl ℂ X.V Y.V
  let v := ContinuousLinearMap.inr ℂ X.V Y.V
  let p := ContinuousLinearMap.fst ℂ X.V Y.V
  let q := ContinuousLinearMap.snd ℂ X.V Y.V
  have hu : Function.Injective u := by
    intro x y hxy
    simpa [u] using congrArg (fun t : X.V × Y.V => t.1) hxy
  have hv : Function.Injective v := by
    intro x y hxy
    simpa [v] using congrArg (fun t : X.V × Y.V => t.2) hxy
  have eu : ∀ g x, u (operators X g x) =
      paired (operators X) (operators Y) g (u x) := by
    intro g x
    apply Prod.ext
    · rfl
    · exact (map_zero (operators Y g)).symm
  have ev : ∀ g y, v (operators Y g y) =
      paired (operators X) (operators Y) g (v y) := by
    intro g y
    apply Prod.ext
    · exact (map_zero (operators X g)).symm
    · rfl
  have h₁ := hL.image u hu eu D
  have h₂ := hM.image v hv ev D
  have hsum := h₁.sup h₂
  have ep : ∀ g z, p (paired (operators X) (operators Y) g z) =
      operators X g (p z) := by
    intro g z
    rfl
  have eq : ∀ g z, q (paired (operators X) (operators Y) g z) =
      operators Y g (q z) := by
    intro g z
    rfl
  have hback :
      finiteSpace (R.native.K.subtype) (paired (operators X) (operators Y)) ≤
        ((finiteSpace (R.native.K.subtype) (operators X)).map u.toLinearMap) ⊔
          ((finiteSpace (R.native.K.subtype) (operators Y)).map v.toLinearMap) := by
    intro z hz
    have hz₁ : z.1 ∈ finiteSpace (R.native.K.subtype) (operators X) :=
      FiniteOrbit.map p ep hz
    have hz₂ : z.2 ∈ finiteSpace (R.native.K.subtype) (operators Y) :=
      FiniteOrbit.map q eq hz
    refine Submodule.mem_sup.mpr ⟨u z.1, ?_, v z.2, ?_, ?_⟩
    · exact Submodule.mem_map.mpr ⟨z.1, hz₁, rfl⟩
    · exact Submodule.mem_map.mpr ⟨z.2, hz₂, rfl⟩
    · apply Prod.ext <;> simp [u, v]
  have hEq := le_antisymm hsum.stable.1 hback
  rw [hEq] at hsum
  exact ⟨h, D, hsum.full⟩

/-- Make the maximal cut on the given group of the action, with its actual quotient topology. -/
theorem maximal_exact {G : Type} [Group G] (X : Action G) (M : Submodule ℂ X.V)
    (c : IsClosed (M : Set X.V)) (s : ∀ g x, x ∈ M → X.act g x ∈ M)
    (h : MaximalIn (whole (operators X)) ⟨M,c,s⟩) :
  ∃ U Z : Action G, Nonempty (ShortExact U X Z) ∧ Z.Simple := by
  let U := WavefrontRow.Incidence.Germs.action (BMSZ.Analysis.StarExact.restricted (operators X) M s)
  let Z := WavefrontRow.Incidence.Germs.action (Globalization.quotient (operators X) M s)
  refine ⟨U, Z, ⟨{
    i := M.subtypeL,
    q := M.mkQL,
    inc := fun _ _ ↦ rfl,
    proj := fun _ _ ↦ rfl,
    closed := c.isClosedEmbedding_subtypeVal,
    openMap := M.isOpenMap_mkQ,
    onto := M.mkQ_surjective,
    exactness := by
      change M.mkQ.ker = M.subtype.range
      rw [Submodule.ker_mkQ, Submodule.range_subtype]
  }⟩, ?_⟩
  constructor
  · exact Submodule.Quotient.nontrivial_iff.mpr (proper_iff.mp h.1)
  · intro N hc hs
    let K : Submodule ℂ X.V := N.comap M.mkQ
    have hKc : IsClosed (K : Set X.V) := by
      exact hc.preimage M.continuous_mkQ
    have hKs : ∀ g x, x ∈ K → X.act g x ∈ K := by
      intro g x hx
      exact hs g (M.mkQ x) hx
    have hMle : M ≤ K := by
      intro x hx
      change M.mkQ x ∈ N
      have hx0 : M.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hx
      rw [hx0]
      exact N.zero_mem
    by_cases hKt : K = ⊤
    · refine Or.inr ?_
      apply Submodule.ext
      intro y
      constructor
      · intro _
        simp
      · intro _
        obtain ⟨x, hx⟩ := M.mkQ_surjective y
        have hxK : x ∈ K := by
          rw [hKt]
          simp
        change M.mkQ x ∈ N at hxK
        rw [hx] at hxK
        exact hxK
    · let V : Invariant (operators X) := ⟨K, hKc, hKs⟩
      have hVle : (⟨M, c, s⟩ : Invariant (operators X)) ≤ V := by
        change M ≤ K
        exact hMle
      have hVlt : V < whole (operators X) := by
        apply proper_iff.mpr
        exact hKt
      have hVeq : V = (⟨M, c, s⟩ : Invariant (operators X)) :=
        h.2 V hVle hVlt
      have hKM : K = M := by
        exact congrArg Subtype.val hVeq
      refine Or.inl ?_
      apply Submodule.ext
      intro y
      simp only [Submodule.mem_bot]
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := M.mkQ_surjective y
        have hxK : x ∈ K := by
          change M.mkQ x ∈ N
          rw [hx]
          exact hy
        have hxM : x ∈ M := by
          rw [← hKM]
          exact hxK
        have hx0 : M.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hxM
        exact hx.symm.trans hx0
      · intro hy
        rw [hy]
        exact N.zero_mem

end BMSZ.Theory.CharacterSpace

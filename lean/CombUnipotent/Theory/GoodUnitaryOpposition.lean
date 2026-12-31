import CombUnipotent.Theory.GoodUnitaryDual

/-! # The smooth dual on signed orbit labels of the good packet -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open TypeA TypeA.Induction UnitaryFock UnitaryLift

theorem opposite_single {a b : SYD → ℕ} {F : SYD} (h : Single a F)
    (he : ∀ E, b (oppose E) = a E) : Single b (oppose F) := by
  refine ⟨?_,(he F).trans h.2⟩
  intro E hE
  have h' := he (oppose E)
  rw [oppose_twice] at h'
  obtain ⟨hf,hl⟩ := h.1 _ (h' ▸ hE)
  exact ⟨by rw [← hf,oppose_twice],h'.trans_le hl⟩

variable {C : Data} {t : PUP} {x : C.M.R}

theorem dual_packet (H : C.Inputs) (p : C.Result t x) :
    let y := C.M.dual t.group x
    (∃ v : C.Packet t.group t.shape.colLens, v.val = y) ∧
      Single (C.cycle t.group t.shape.colLens y) (oppose t.signData) := by
  have hs := H.duality.admissible _ _ p.simple
  have hc := H.duality.central _ _ p.simple _ p.bound.1
  rw [dual_parameter] at hc
  obtain ⟨hb,hz⟩ := H.duality.transpose t _ p.simple p.bound.2
  have ha := H.classical.primitive t _ hs ⟨hc,hb⟩
  exact ⟨⟨⟨_,hs,ha⟩,rfl⟩,opposite_single p.top hz⟩

theorem dual_ne (H : C.Inputs) (p : C.Result t x) (h : oppose t.signData ≠ t.signData) :
    C.M.dual t.group x ≠ x := by
  intro he
  have ht := (dual_packet H p).2
  rw [he] at ht
  exact h (single_unique p.top ht)

variable {xs : DualPart} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}

theorem dual_fixed (H : C.Inputs) (hp : ∀ k ∈ xs, 0 < k) (hg : TypeA.Good cv xs)
    (u : UnitFixed (diagram xs hs) pq) :
    let y := C.M.dual (cv,pq) (C.construct H hs hp hg pq u).val
    (∃ v : C.Packet (cv,pq) xs, v.val = y) ∧
      Single (C.cycle (cv,pq) xs y) (oppose (unitaryFixedEquiv _ _ u).val.val) := by
  let z := pupFixed hs hp hg pq u
  have he : z.group = (cv,pq) := Prod.ext rfl u.property
  have hl : z.shape.colLens = xs := YoungDiagram.colLens_ofColLens hp
  have h := dual_packet H (C.run H z)
  rw [he,hl] at h
  exact h

variable {D : LocalData} [hUnitaryTensors : Fact (LocalData.UnitaryTensorsOn D)]
  [hUnitaryOrigin : Fact (LocalData.UnitaryOriginOn D)]
  [hUnitaryPrimitive : Fact (LocalData.UnitaryPrimitiveOn D)]
  [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
  [hUnitaryDuality : Fact (LocalData.UnitaryDualityOn D)]
  [hUnitaryTheta : Fact (LocalData.UnitaryThetaOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)] (h : C ∈ D.unitaryLifts)
  (hm : C.M ∈ D.unitarySystems) {P : A.Unitary hs cv pq}
  (hP : A.Problem.unitary P ∈ D.typeA) (hg : TypeA.Good cv xs)
  (same : P.model.U = C.Packet (cv,pq) xs)

include hP same

/-- The contragredient exchanges the two multiplicities in every even row length. -/
theorem dual_iff (u v : UnitFixed (diagram xs hs) pq) :
    let f := C.construct (Data.inputs h hm) hs P.positive hg pq
    C.M.dual (cv,pq) (f u).val = (f v).val ↔
      oppose (unitaryFixedEquiv _ _ u).val.val = (unitaryFixedEquiv _ _ v).val.val := by
  let H := Data.inputs h hm
  obtain ⟨⟨w,hw⟩,ht⟩ := dual_fixed H P.positive hg u
  have hv := (C.fixed H hs P.positive hg pq v).2.2.2.2.2
  change Single (C.cycle (cv,pq) xs (C.construct H hs P.positive hg pq v).val) _ at hv
  dsimp only
  constructor
  · intro he
    rw [he] at ht
    exact single_unique hv ht
  · intro he
    rw [he,← hw] at ht
    obtain ⟨e,he'⟩ := Data.cycle_bijection h hm hP same hg
    have heq := e.injective (((he' w _).mp ht).trans ((he' _ _).mp hv).symm)
    exact hw.symm.trans (congrArg Subtype.val heq)

theorem self_dual_iff (u : UnitFixed (diagram xs hs) pq) :
    let x := C.construct (Data.inputs h hm) hs P.positive hg pq u
    let F := (unitaryFixedEquiv _ _ u).val.val
    C.M.dual (cv,pq) x.val = x.val ↔
      ∀ i, (F.value (2*i+1)).1 = (F.value (2*i+1)).2 :=
  (dual_iff h hm hP hg same u u).trans (oppose_fixed _)

include h hm hg in
/-- The involution on representation classes follows from the signed action. -/
theorem dual_permutation :
    ∃ σ : Equiv.Perm (C.Packet (cv,pq) xs), Function.Involutive σ ∧
      ∀ x, (σ x).val = C.M.dual (cv,pq) x.val := by
  let H := Data.inputs h hm
  let f := C.construct H hs P.positive hg pq
  have hf : Function.Surjective f := (Data.thm_12_5 h hm hP hg same).1.2
  have ex (x : C.Packet (cv,pq) xs) : ∃ y : C.Packet (cv,pq) xs,
      y.val = C.M.dual (cv,pq) x.val := by
    obtain ⟨u,rfl⟩ := hf x
    exact (dual_fixed H P.positive hg u).1
  choose σ hσ using ex
  have hi : Function.Involutive σ := by
    intro x
    obtain ⟨u,rfl⟩ := hf x
    obtain ⟨v,hv⟩ := hf (σ (f u))
    have he := (dual_iff h hm hP hg same u v).mp ((hσ _).symm.trans (congrArg Subtype.val hv.symm))
    apply Subtype.ext
    rw [← hv,hσ]
    apply (dual_iff h hm hP hg same v u).mpr
    rw [← he,oppose_twice]
  exact ⟨⟨σ,σ,hi,hi⟩,hi,hσ⟩

end BMSZ.Theory.GoodUnitary

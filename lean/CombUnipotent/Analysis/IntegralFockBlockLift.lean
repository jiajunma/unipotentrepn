import CombUnipotent.Analysis.IntegralFockDoubleTransport

/-! # Lifting both signed types of matrix inclusion -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U R : ClassicalGroup}
  (a : A.CoverData) (r : R.CoverData) (δ : ℤ)
  (f : A.G →* R.H) (hf : Continuous f)
  (hk : ∀ k : A.native.K, f k ∈ R.matrix.compact)

open NativeMiddle

include a r hf hk in
theorem lift_mp (ha : A.sig.kind = .M) (hr : R.sig.kind = .M)
    (hd : ∀ k : A.native.K, ∀ v, R.native.cover.proj v = f k →
      gradeDet R.native.defining v = gradeDet A.native.defining k ^ δ) :
    ∃ j : A.G →* R.G, Continuous j ∧ (∀ g, R.native.cover.proj (j g) = f g) ∧
      ∀ k : A.native.K, r.standard.line.value (j k) = a.standard.line.value k ^ δ := by
  let z (k : A.native.K) := a.standard.line.value k ^ δ
  have hc : Continuous z := (A.native.continuous_active a.finite a.standard.line
    (Or.inr (Or.inl ha))).zpow₀ δ (fun k ↦ Or.inl (a.standard.line.ne k.prop))
  have h (k : A.native.K) : ∃ y, compactPair r y = (f k,z k) := by
    obtain ⟨v,hv⟩ := R.native.cover.onto (f k)
    let x : R.native.K := ⟨v,show R.native.cover.proj v ∈ R.matrix.compact from hv.symm ▸ hk k⟩
    rw [← hv]
    refine compactPair_image r hr x _ (zpow_ne_zero δ (a.standard.line.ne k.prop)) ?_
    change (a.standard.line.value k ^ δ) ^ 2 = gradeDet R.native.defining v
    rw [hd k v hv,← a.standard.line.square ha k k.prop,sq,sq,mul_zpow]
  choose w hw using h
  let ψ : A.native.K →* R.native.K :=
    { toFun := w
      map_one' := compactPair_injective r hr (by
        rw [hw,map_one,Subgroup.coe_one,map_one]
        change ((1 : R.H),a.standard.line.value 1 ^ δ) = _
        rw [a.standard.line.one,one_zpow]
        rfl)
      map_mul' x y := compactPair_injective r hr (by
        rw [hw,map_mul,hw,hw,Subgroup.coe_mul,map_mul]
        exact Prod.ext rfl (by
          change a.standard.line.value (x.val * y.val) ^ δ = _
          rw [a.standard.line.mul _ x.prop _ y.prop,mul_zpow]
          rfl)) }
  have hψ : Continuous ψ := (compactPair_embedding r hr).continuous_iff.mpr
    (((hf.comp continuous_subtypeVal).prodMk hc).congr (fun k ↦ (hw k).symm))
  obtain ⟨j,hj,hp,hq⟩ := a.lift r f hf (R.native.K.subtype.comp ψ)
    (continuous_subtypeVal.comp hψ) (fun k ↦ congrArg Prod.fst (hw k))
  refine ⟨j,hj,hp,fun k ↦ ?_⟩
  rw [hq]
  exact congrArg Prod.snd (hw k)

include a r hf hk in
theorem lift (hm : A.sig.kind = .M ↔ R.sig.kind = .M) (hs : δ = 1 ∨ δ = -1)
    (hinj : ∀ g, f g = 1 → A.native.defining.data.rep g = 1)
    (hd : A.sig.kind = .M → ∀ k : A.native.K, ∀ v, R.native.cover.proj v = f k →
      gradeDet R.native.defining v = gradeDet A.native.defining k ^ δ) :
    ∃ j : A.G →* R.G, Continuous j ∧ (∀ g, R.native.cover.proj (j g) = f g) ∧
      Function.Injective j := by
  by_cases ha : A.sig.kind = .M
  · obtain ⟨j,hj,hp,hq⟩ := lift_mp a r δ f hf hk ha (hm.mp ha) (hd ha)
    refine ⟨j,hj,hp,(injective_iff_map_eq_one j).mpr fun x hx ↦ ?_⟩
    have he := hinj x (by rw [← hp,hx,map_one])
    refine a.standard.line.genuine ha x he ?_
    have hu : r.standard.line.value (j x) = a.standard.line.value x ^ δ :=
      hq ⟨x,ker_compact he⟩
    rw [hx,r.standard.line.one] at hu
    rcases hs with rfl | rfl <;> simpa using hu.symm
  let e := MulEquiv.ofBijective R.native.cover.proj
    ⟨r.linear (mt hm.mpr ha),R.native.cover.onto⟩
  have hc : Continuous e.symm :=
    (R.native.cover.openMap.isQuotientMap R.native.cover.cont
      R.native.cover.onto).continuous_iff.mpr (continuous_id.congr
        fun x ↦ (e.symm_apply_apply x).symm)
  let j := e.symm.toMonoidHom.comp f
  have hj (g) : R.native.cover.proj (j g) = f g := e.apply_symm_apply _
  refine ⟨j,hc.comp hf,hj,(injective_iff_map_eq_one j).mpr fun x hx ↦ ?_⟩
  apply a.linear ha
  apply A.matrix.rep.injective
  rw [map_one,map_one]
  exact hinj x (by rw [← hj,hx,map_one])

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block

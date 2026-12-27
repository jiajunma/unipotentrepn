import CombUnipotent.Analysis.IntegralFockBlockContinuity

/-! # Opposite and ordinary continuous genuine embeddings -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U R : ClassicalGroup} (d : OrthogonalSum R.space A.space U.space)
  (a : A.CoverData) (u : U.CoverData) (r : R.CoverData)
  (ha : R.sig.kind = .M ↔ A.sig.kind = .M)
  (hu : R.sig.kind = .M ↔ U.sig.kind = .M)

include a u r ha hu in
theorem first :
    ∃ j : A.G →* R.G, Continuous j ∧
      (∀ g, R.native.cover.proj (j g) = matrix d (g,1)) ∧ Function.Injective j := by
  let f : A.G →* R.H := (matrix d).comp (MonoidHom.inl A.G U.G)
  refine lift a r (-1) f ((continuous d).comp (continuous_id.prodMk continuous_const))
    (fun k ↦ matrix_compact d k 1) ha.symm (.inr rfl)
    (fun g h ↦ (matrix_ker d (g := g) (y := 1) h).1) ?_
  intro hm k v hv
  have hr := ha.mpr hm
  rw [det d a u r hm (hu.mp hr) hr k 1 v hv,
    gradeDet_kernel (A := U.native.defining) (map_one _),mul_one,zpow_neg_one]

include a u r ha hu in
theorem last :
    ∃ ι : U.G →* R.G, Continuous ι ∧
      (∀ y, R.native.cover.proj (ι y) = matrix d (1,y)) ∧ Function.Injective ι := by
  let f : U.G →* R.H := (matrix d).comp (MonoidHom.inr A.G U.G)
  refine lift u r 1 f ((continuous d).comp (continuous_const.prodMk continuous_id))
    (fun k ↦ matrix_compact d 1 k) hu.symm (.inl rfl)
    (fun y h ↦ (matrix_ker d (g := 1) (y := y) h).2) ?_
  intro hm k v hv
  have hr := hu.mpr hm
  rw [det d a u r (ha.mp hr) hm hr 1 k v hv,Subgroup.coe_one,
    gradeDet_kernel (A := A.native.defining) (map_one _),inv_one,one_mul,zpow_one]

variable {j : A.G →* R.G} {ι : U.G →* R.G}
  (hj : Continuous j) (hι : Continuous ι)
  (hp : ∀ g, R.native.cover.proj (j g) = matrix d (g,1))
  (hq : ∀ y, R.native.cover.proj (ι y) = matrix d (1,y))

include hp hq in
theorem joint (g : A.G) (y : U.G) :
    R.native.cover.proj (j g * ι y) = matrix d (g,y) := by
  rw [map_mul,hp,hq,← map_mul]
  simp

include a u r hj hι hp hq in
theorem commute (g : A.G) (y : U.G) : Commute (j g) (ι y) := by
  have he (x : A.G) (z : U.G) :
      R.native.cover.proj (j x * ι z) = R.native.cover.proj (ι z * j x) := by
    rw [joint d hp hq,map_mul,hq,hp,← map_mul]
    simp
  refine a.agree r (hj.mul continuous_const) (continuous_const.mul hj)
    (fun x ↦ he x y) (fun k ↦ ?_) g
  refine u.agree r (continuous_const.mul hι) (hι.mul continuous_const)
    (he k) (fun b ↦ ?_) y
  by_cases h : R.sig.kind = .M
  · have hk : j k ∈ R.native.K := by
      change R.native.cover.proj _ ∈ R.matrix.compact
      rw [hp]
      exact matrix_compact d k 1
    have hb : ι b ∈ R.native.K := by
      change R.native.cover.proj _ ∈ R.matrix.compact
      rw [hq]
      exact matrix_compact d 1 b
    have hc : r.standard.line.value (j k * ι b) = r.standard.line.value (ι b * j k) := by
      rw [r.standard.line.mul _ hk _ hb,r.standard.line.mul _ hb _ hk,mul_comm]
    exact congrArg Subtype.val (NativeMiddle.compactPair_injective r h
      (show NativeMiddle.compactPair r ⟨_,R.native.K.mul_mem hk hb⟩ =
        NativeMiddle.compactPair r ⟨_,R.native.K.mul_mem hb hk⟩ from Prod.ext (he k b) hc))
  exact r.linear h (he k b)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block

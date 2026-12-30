import CombUnipotent.Theory.JAMSGroupChart

/-! # The actual defining form and its infinitesimal isometries -/

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS.Family
set_option maxHeartbeats 1200000

/-- Choose adapted coordinates on any valid defining space, including dimension zero. -/
theorem group_adapted_exists (S : ClassicalGroup) :
  ∃ b : GroupBasis S, IsAdapted b := by
  have hr : Module.finrank ℂ (Fin S.sig.dim → ℂ) = Module.finrank ℂ S.V := by
    rw [S.rank]
    simp
  let f : GroupBasis S := LinearEquiv.ofFinrankEq _ _ hr
  have he : S.space.ε = (standardGroup S.sig).space.ε := by
    rw [S.native.matched.eps, (standardGroup S.sig).native.matched.eps, standardGroup_sig]
  exact bilinear_identification f S.space.nondegenerate
    (gram_nondegenerate (signature_classicalSize S.sig)) S.space.B_swap
    (by simpa only [he] using gram_signature_swap S.sig)

/-- Conjugation preserves and reflects the infinitesimal form equation. -/
theorem group_skew_iff {S : ClassicalGroup} (b : GroupBasis S) (hb : IsAdapted b) (A : Module.End ℂ S.V) :
  groupCoordinates b A ∈ skewAdjointMatricesLieSubalgebra ((family S.sig.kind).gram S.sig.dim) ↔
      A ∈ BMSZ.AC.matrixLie S.space := by
  let Q := ((family S.sig.kind).gram S.sig.dim).toBilin'
  let F := b.symm.toLinearMap.comp (A.comp b.toLinearMap)
  have hF : ∀ x, b (F x) = A (b x) := by simp [F]
  have hs := column_skew_iff Q F
  have hQ : Q.toMatrix' = (family S.sig.kind).gram S.sig.dim := by simp [Q]
  rw [hQ] at hs
  change LinearMap.toMatrix' F ∈ _ ↔ ∀ x y, S.space.B (A x) y + S.space.B x (A y) = 0
  rw [hs]
  change ∀ x y, S.space.B (b x) (b y) = Q x y at hb
  constructor
  · intro h x y
    obtain ⟨x', rfl⟩ := b.surjective x
    obtain ⟨y', rfl⟩ := b.surjective y
    have h' := h x' y'
    rw [← hb, ← hb, hF, hF] at h'
    exact h'
  · intro h x y
    have h' := h (b x) (b y)
    rw [← hb, ← hb, hF, hF]
    exact h'

/-- Restrict the column coordinates to the specified Lie subalgebras. -/
theorem restrict_to_group_lie {S : ClassicalGroup} (b : GroupBasis S)
    (h : ∀ A, groupCoordinates b A ∈ skewAdjointMatricesLieSubalgebra ((family S.sig.kind).gram S.sig.dim) ↔
      A ∈ BMSZ.AC.matrixLie S.space) :
  ∃ e : BMSZ.AC.matrixLie S.space ≃ₗ⁅ℂ⁆ (family S.sig.kind).Lie S.sig.dim,
        ∀ X, (e X).val = groupCoordinates b X.val := by
  let f := (groupCoordinates b).toLieEquiv.toLieHom
  let r : BMSZ.AC.matrixLie S.space →ₗ⁅ℂ⁆ (family S.sig.kind).Lie S.sig.dim :=
    { toFun := fun x ↦ ⟨f x.val, (h x.val).mpr x.property⟩,
      map_add' := fun x y ↦ Subtype.ext (map_add f x.val y.val),
      map_smul' := fun a x ↦ Subtype.ext (map_smul f a x.val),
      map_lie' := fun {x y} ↦ Subtype.ext (LieHom.map_lie f x.val y.val) }
  have hr : Function.Bijective r := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply (groupCoordinates b).injective
      exact congrArg Subtype.val hxy
    · intro y
      obtain ⟨x, hx⟩ := (groupCoordinates b).surjective y.val
      refine ⟨⟨x, (h x).mp ?_⟩, ?_⟩
      · rw [hx]
        exact y.property
      · apply Subtype.ext
        exact hx
  refine ⟨LieEquiv.ofBijective r hr, ?_⟩
  intro X
  rfl

end BMSZ.Theory.Paper.JAMS.Family

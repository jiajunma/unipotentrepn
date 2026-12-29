import CombUnipotent.Howe.JointScalar

/-!
# Uniform control of scalar coefficients on a dual ball

A map out of the target into a normed space gives a family of scalar
coefficients indexed by the dual ball. For fixed oscillator vector
the dependence on the dual variable has closed graph. Apply uniform
boundedness to the family of operators on the oscillator.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe Bornology

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} {J : Pairing X.V U.V}
  (a : Contragredient P.source (operators X) (operators U) J)
  (b : P.howePair.Joint U Y) (hy : CasselmanWallach P.target (operators Y))
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (q : Y.V →L[ℂ] H)

def scalarFamily (w : Model P.dim) : (H →L[ℂ] ℂ) →ₗ[ℂ] X.V where
  toFun L := scalarMap a b hy (L.comp q) w
  map_add' L M := by
    apply (OpenCell.Compact.flip_paired a.pairing).ext
    intro u
    simp only [LinearMap.flip_apply,map_add,LinearMap.add_apply,scalar_apply]
    rfl
  map_smul' c L := by
    apply (OpenCell.Compact.flip_paired a.pairing).ext
    intro u
    simp only [LinearMap.flip_apply,map_smul,LinearMap.smul_apply,scalar_apply,RingHom.id_apply]
    rfl

theorem scalar_continuous (w : Model P.dim) :
    Continuous (scalarFamily a b hy q w) := by
  have := a.left.poly
  have := a.left.count
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have := a.left.complete
  let f := scalarFamily a b hy q w
  have he : (f.graph : Set ((H →L[ℂ] ℂ) × X.V)) =
      {z | ∀ u, J z.2 u = z.1 (q (b.B u w))} := by
    ext z
    rw [SetLike.mem_coe,LinearMap.mem_graph_iff,Set.mem_setOf_eq]
    constructor
    · intro h u
      rw [h]
      exact scalar_apply a b hy (z.1.comp q) w u
    intro h
    apply (OpenCell.Compact.flip_paired a.pairing).ext
    intro u
    exact (h u).trans (scalar_apply a b hy (z.1.comp q) w u).symm
  have hc : IsClosed (f.graph : Set ((H →L[ℂ] ℂ) × X.V)) := by
    rw [he,Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_eq
      (a.pairing.continuous.comp (continuous_snd.prodMk continuous_const))
      (continuous_fst.clm_apply continuous_const)
  have ho : Function.Surjective (fun z : f.graph ↦ z.val.1) := fun L ↦ ⟨⟨(L,f L),rfl⟩,rfl⟩
  apply ((projection_open hc ho).isQuotientMap (continuous_fst.comp continuous_subtypeVal)
    ho).continuous_iff.mpr
  exact (continuous_snd.comp continuous_subtypeVal).congr fun z ↦ z.prop

theorem scalar_uniform (p : Seminorm ℂ X.V) (hp : Continuous p) :
    ∃ r : Seminorm ℂ (Model P.dim), Continuous r ∧
      ∀ L : H →L[ℂ] ℂ, ‖L‖ ≤ 1 → ∀ w, p (scalarMap a b hy (L.comp q) w) ≤ r w := by
  have := a.left.poly
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have := OpenCell.frechet_baire (Model P.dim)
  let D := {L : H →L[ℂ] ℂ // ‖L‖ ≤ 1}
  let T (L : D) := scalarMap a b hy (L.val.comp q)
  have hb (w) : IsVonNBounded ℂ (Set.range fun L ↦ T L w) := by
    let f : (H →L[ℂ] ℂ) →L[ℂ] X.V :=
      ⟨scalarFamily a b hy q w,scalar_continuous a b hy q w⟩
    refine ((NormedSpace.isVonNBounded_closedBall ℂ (H →L[ℂ] ℂ) 1).image f).subset ?_
    rintro _ ⟨L,rfl⟩
    exact ⟨L.val,by simpa using L.prop,rfl⟩
  have he := PolynormableSpace.banach_steinhaus (𝓕 := T) hb
  obtain ⟨r,hc,h⟩ := ((PolynormableSpace.withSeminorms ℂ X.V
    ).uniformEquicontinuous_iff_exists_continuous_seminorm
      (fun L ↦ (T L).toLinearMap)).mp he ⟨p,hp⟩
  exact ⟨r,hc,fun L hL w ↦ h ⟨L,hL⟩ w⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

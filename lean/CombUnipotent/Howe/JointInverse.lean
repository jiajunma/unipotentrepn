import CombUnipotent.Howe.JointControl

/-!
# Inverting contraction against a specified smooth contragredient

Every invariant bilinear map to a simple target has a unique continuous
paired lift. The proof includes the zero map, and uses the quotient and
seminorm estimates only for the nonzero case.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual StarExact.Decay BMSZ.Howe

attribute [local instance] Two.model_poly CompletedTensor.polynormable

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} {J : Pairing X.V U.V}
  (a : Contragredient P.source (operators X) (operators U) J)
  (b : P.howePair.Joint U Y) (hy : CasselmanWallach P.target (operators Y))
  (sy : Y.Simple)

theorem joint_lift_of_open (q : Model P.dim →L[ℂ] Y.V)
    (hq : Function.Surjective q) (ho : IsOpenMap q) :
    ∃ T : P.howePair.W.V →L[ℂ] (tensor Y X).V, ∀ w u, dualSlice (P := P) a hy u (T w) = b.B u w := by
    let B (u) : Model P.dim →L[ℂ] Y.V := ⟨b.B u,b.continuous_right u⟩
    exact dense_slices (finiteSpace A.native.K.subtype P.sourceOperators) P.dense_source_finite
      (dualSlice (P := P) a hy) B (dualSlice_separates (P := P) a hy) (joint_representative a b hy)
      (joint_control a b hy q hq ho)

include sy in
theorem joint_lift :
    ∃ T : P.howePair.W.V →L[ℂ] (tensor Y X).V, ∀ w u, dualSlice (P := P) a hy u (T w) = b.B u w := by
  by_cases hb : b.Nonzero
  · obtain ⟨q,hq,ho⟩ := joint_quotient b hb hy sy
    exact joint_lift_of_open a b hy q hq ho
  refine ⟨0,fun w u ↦ ?_⟩
  exact (map_zero (dualSlice (P := P) a hy u)).trans
    (Classical.byContradiction fun hn ↦ hb ⟨u,w,Ne.symm hn⟩)

include sy in
theorem inverse_contraction :
    ∃! f : P.howePair.W.V →L[ℂ] (tensor Y X).V,
      ∃ hf : P.howePair.W.Intertwines (tensor Y X) f,
        ∀ u w, (contracted a hy hf).B u w = b.B u w := by
  obtain ⟨f,hf⟩ := joint_lift a b hy sy
  have h := lift_equivariant a hy b f hf
  refine ⟨f,⟨h,fun u w ↦ hf w u⟩,?_⟩
  rintro g ⟨hg,he⟩
  exact contracted_injective a hy hg h (fun u w ↦ (he u w).trans (hf w u).symm)

include a in
theorem related_paired (sx : X.Simple) (h : P.howePair.Related U Y) :
    P.howePair.Paired X Y := by
  obtain ⟨_,_,hy,sy,b,u,w,hn⟩ := h
  obtain ⟨f,hf⟩ := joint_lift a b hy sy
  refine ⟨a.left,sx,hy,sy,f,lift_equivariant a hy b f hf,w,fun hw ↦ ?_⟩
  exact hn ((hf w u).symm.trans ((congrArg (dualSlice (P := P) a hy u) hw).trans (map_zero _)))

include a in
theorem paired_iff_related (sx : X.Simple) (su : U.Simple) :
    P.howePair.Paired X Y ↔ P.howePair.Related U Y :=
  ⟨fun h ↦ paired_related su h a,related_paired a sx⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

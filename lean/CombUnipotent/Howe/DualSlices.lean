import CombUnipotent.Howe.PairedContraction

/-!
# Slices against the given smooth contragredient

These slices on the completed product are defined independently of
any oscillator map. They separate points by transposition, and their
covariance tests equivariance of a candidate lift.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary
open BMSZ.Howe.Tensor

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} {J : Pairing X.V U.V}
  (a : Contragredient P.source (operators X) (operators U) J)
  (hy : CasselmanWallach P.target (operators Y))

def dualSlice (u : U.V) : CompletedTensor Y.V X.V →L[ℂ] Y.V := by
  have := hy.poly
  have := hy.complete
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  exact slice (BMSZ.Howe.Tensor.dual J a.pairing.continuous u)

theorem dualSlice_pure (u : U.V) (y : Y.V) (x : X.V) :
    dualSlice (P := P) a hy u (pureTensor y x) = J x u • y := by
  have := hy.poly
  have := hy.complete
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  exact slice_pure (BMSZ.Howe.Tensor.dual J a.pairing.continuous u) y x

theorem dualSlice_separates (z t : CompletedTensor Y.V X.V)
    (h : ∀ u, dualSlice (P := P) a hy u z = dualSlice (P := P) a hy u t) : z = t := by
  have := hy.poly
  have := hy.count
  have := hy.complete
  have := a.left.poly
  have := a.left.complete
  have := Moment.separating (X := Y.V)
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  apply sub_eq_zero.mp
  apply tensor_detect (Y := Y) a.left
  intro L
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro M
  have hz : slice M (CompletedTensor.swap (z-t)) = 0 := by
    apply a.pairing.left
    intro u
    refine (slice_swap M (BMSZ.Howe.Tensor.dual J a.pairing.continuous u) (z-t)).symm.trans ?_
    change M (dualSlice (P := P) a hy u (z-t)) = 0
    rw [map_sub,h,sub_self,map_zero]
  rw [slice_swap,hz,map_zero,map_zero]

theorem dualSlice_act (g : S.G) (k : A.G) (u : U.V) (z : CompletedTensor Y.V X.V) :
    dualSlice (P := P) a hy (U.act k u) ((tensor Y X).act (g,k) z) = Y.act g (dualSlice (P := P) a hy u z) := by
  have := hy.poly
  have := hy.complete
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  refine (slice_map (operators Y g) (operators X k)
    (BMSZ.Howe.Tensor.dual J a.pairing.continuous (U.act k u)) z).trans ?_
  rw [dual_action (P := P) a]
  rfl

theorem lift_equivariant (b : P.howePair.Joint U Y)
    (T : P.howePair.W.V →L[ℂ] (tensor Y X).V)
    (h : ∀ w u, dualSlice (P := P) a hy u (T w) = b.B u w) :
    P.howePair.W.Intertwines (tensor Y X) T := by
  rintro ⟨g,k⟩ w
  apply dualSlice_separates (P := P) a hy
  intro v
  have he' (j : A.G) : U.act j (U.act j⁻¹ v) = v := by
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
    rfl
  have he := he' k
  exact (congrArg (fun u ↦ dualSlice (P := P) a hy u (T (P.howePair.W.act (g,k) w))) he.symm).trans <|
    (h _ _).trans <| (b.equivariant g k (U.act k⁻¹ v) w).trans <|
    (congrArg (Y.act g) (h w _).symm).trans <|
    (dualSlice_act (P := P) a hy g k (U.act k⁻¹ v) (T w)).symm.trans <|
    congrArg (fun u ↦ dualSlice (P := P) a hy u ((tensor Y X).act (g,k) (T w))) he

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

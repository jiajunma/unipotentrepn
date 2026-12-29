import CombUnipotent.Howe.PairedDetection
import CombUnipotent.Howe.TensorContraction

/-!
# Comparison with the tensor convention of JAMS

Let X and U be in smooth contragredience. A paired map into the
tensor of Y and X gives an invariant joint map with input U. The
assignment detects nonzero maps and equality of maps.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary
open BMSZ.Howe.Tensor

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} {J : Pairing X.V U.V}
  (a : Contragredient P.source (operators X) (operators U) J)
  (hy : CasselmanWallach P.target (operators Y))
  {f g : P.howePair.W.V →L[ℂ] (tensor Y X).V}
  (hf : P.howePair.W.Intertwines (tensor Y X) f)
  (hg : P.howePair.W.Intertwines (tensor Y X) g)

include a in
theorem dual_action (h : A.G) (u : U.V) :
    (BMSZ.Howe.Tensor.dual J a.pairing.continuous (U.act h u)).comp (operators X h) =
      BMSZ.Howe.Tensor.dual J a.pairing.continuous u := by
  apply ContinuousLinearMap.ext
  intro x
  change J (operators X h x) (operators U h u) = J x u
  rw [a.pairing.adjoint]
  change J ((operators X h⁻¹ * operators X h) x) u = J x u
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

set_option maxHeartbeats 800000 in
theorem contracted_continuous :
    Continuous (fun z : U.V × P.howePair.W.V ↦ (pairedSlices a.left hy hf).B
      (BMSZ.Howe.Tensor.dual J a.pairing.continuous z.1) z.2) := by
  have := a.left.poly
  have := a.right.poly
  have := hy.poly
  have := hy.complete
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  let t : P.howePair.W.V →L[ℂ] CompletedTensor Y.V X.V := f
  have h : Continuous (fun z : U.V × P.howePair.W.V ↦ (z.1,t z.2)) :=
    continuous_fst.prodMk (t.continuous.comp continuous_snd)
  change Continuous (fun z : U.V × P.howePair.W.V ↦
    slice (BMSZ.Howe.Tensor.dual J a.pairing.continuous z.1) (t z.2))
  have hh := (BMSZ.Howe.Tensor.continuous_contraction (X := X.V) (U := U.V) (Y := Y.V) J
    a.pairing.continuous).comp h
  exact hh

def contracted : P.howePair.Joint U Y where
  B := (pairedSlices a.left hy hf).B.comp (BMSZ.Howe.Tensor.dual J a.pairing.continuous)
  continuous := contracted_continuous a hy hf
  equivariant g h u w :=
    ((pairedSlices a.left hy hf).covB g h
      (BMSZ.Howe.Tensor.dual J a.pairing.continuous (U.act h u)) w).trans
        (congrArg (fun L : X.V →L[ℂ] ℂ ↦ Y.act g ((pairedSlices a.left hy hf).B L w))
          (dual_action (P := P) a h u))

theorem contracted_value (u : U.V) (w : P.howePair.W.V) :
    (contracted a hy hf).B u w =
      (pairedSlices a.left hy hf).B (BMSZ.Howe.Tensor.dual J a.pairing.continuous u) w := rfl

theorem contracted_detects (w : P.howePair.W.V)
    (h : ∀ u, (contracted a hy hf).B u w = 0) : f w = 0 := by
  have := hy.poly
  have := hy.count
  have := hy.complete
  have := Moment.separating (X := Y.V)
  let b := pairedSlices a.left hy hf
  have hz (M) : b.A M w = 0 := by
    apply a.pairing.left
    intro u
    exact (b.transpose (BMSZ.Howe.Tensor.dual J a.pairing.continuous u) M w).symm.trans
      ((congrArg M (h u)).trans (map_zero M))
  apply tensor_detect (Y := Y) a.left
  intro L
  change b.B L w = 0
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro M
  rw [b.transpose,hz,map_zero,map_zero]

theorem contracted_nonzero (hn : ∃ w, f w ≠ 0) : (contracted a hy hf).Nonzero := by
  obtain ⟨w,hw⟩ := hn
  by_contra h
  exact hw (contracted_detects a hy hf w (fun u ↦
    Classical.byContradiction fun e ↦ h ⟨u,w,e⟩))

theorem contracted_injective
    (h : ∀ u w, (contracted a hy hf).B u w = (contracted a hy hg).B u w) : f = g := by
  have hd : P.howePair.W.Intertwines (tensor Y X) (f-g) := by
    intro k w
    change f (P.howePair.W.act k w) - g (P.howePair.W.act k w) = (tensor Y X).act k (f w - g w)
    exact (congrArg₂ (· - ·) (hf k w) (hg k w)).trans (map_sub ((tensor Y X).act k) _ _).symm
  have := hy.poly
  have := hy.complete
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  ext w
  apply sub_eq_zero.mp
  apply contracted_detects a hy hd w
  intro u
  let z : CompletedTensor Y.V X.V := f w
  let t : CompletedTensor Y.V X.V := g w
  change slice (BMSZ.Howe.Tensor.dual J a.pairing.continuous u) (z - t) = 0
  rw [map_sub,sub_eq_zero]
  exact h u w

theorem paired_related (su : U.Simple) (h : P.howePair.Paired X Y)
    (a : Contragredient P.source (operators X) (operators U) J) :
    P.howePair.Related U Y := by
  obtain ⟨_,_,hy,sy,f,hf,hn⟩ := h
  exact ⟨a.right,su,hy,sy,contracted a hy hf,contracted_nonzero a hy hf hn⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

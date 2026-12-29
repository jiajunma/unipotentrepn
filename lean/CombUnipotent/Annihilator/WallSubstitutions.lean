import CombUnipotent.Annihilator.WallReturnRows
import CombUnipotent.Annihilator.WallForward
import CombUnipotent.Annihilator.WallClassSum
import CombUnipotent.Annihilator.WallSimpleImage
import CombUnipotent.Annihilator.OneLabel
import CombUnipotent.Annihilator.WallRoundTrip

/-! # Realize the forward and reverse substitutions on the actual rows
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem wall_substitutions [Fintype R.weyl] (P : Products T Y.obj)
    (c : Central R) (lam : B.Weight) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (hd : R.DominantWeight (lam+q.val)) :
    ∃ a : I → List I, (∀ u : R.weyl, ((Z.factors (u.val (lam+p.val))).flatMap a).Perm
      (Z.factors (u.val (lam+q.val)))) ∧ ∀ u : R.weyl,
        a (Z.label (u.val (lam+p.val))) = [] ∨
        a (Z.label (u.val (lam+p.val))) = [Z.label (u.val (lam+q.val))] := by
  obtain ⟨A, a, ha, hva⟩ := Z.to_wall P c lam p q hr hdp hd
  obtain ⟨E, b, l, hb, hp, hw, hve⟩ := Z.out_of_wall P c lam p q hr hdp hd
  have hpa (u : R.weyl) : ((Z.factors (u.val (lam+p.val))).flatMap a).Perm
      (Z.factors (u.val (lam+q.val))) := by
    apply class_perm
    rw [← Translation.map_class A a ha]
    exact hva u
  let row (u : R.weyl) (β : Q.Q) := Z.factors (u.val (lam+q.val+β.val))
  have hpb (u : R.weyl) : ((Z.factors (u.val (lam+q.val))).flatMap b).Perm
      (l.flatMap (row u)) := by
    apply class_perm
    rw [← Translation.map_class E b hb, Translation.class_flat]
    exact hve u
  refine ⟨a, hpa, fun u ↦ Z.wall_simple_image Q lam p q hr hdp hd a b ?_ hpa ?_ ?_ u⟩
  · intro w
    apply (hpb w).mem_iff.mpr
    refine List.mem_flatMap.mpr ⟨p-q, hp, ?_⟩
    dsimp only [row]
    rw [show lam+q.val+(p-q : Q.Q).val = lam+p.val by simp [add_assoc]]
    exact Z.head_occurs _
  · intro w
    apply Translation.pure_class l.length
    rw [← Translation.map_class A a ha, ← hb]
    exact Z.round_trip lam p q A E l hva hw hve w
  · intro w i hi
    obtain ⟨β, hβ, hi'⟩ := List.mem_flatMap.mp ((hpb w).mem_iff.mp hi)
    obtain ⟨s, hsp, hsq⟩ := hw β hβ
    refine ⟨w*s, ?_, ?_⟩
    · change Z.label (w.val (s.val (lam+q.val))) = _
      rw [hsq]
    · change i ∈ Z.factors (w.val (s.val (lam+p.val)))
      rw [hsp]
      exact hi'

end BMSZ.Counting.Continuation.AV.Standards

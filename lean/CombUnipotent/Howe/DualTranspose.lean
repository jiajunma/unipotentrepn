import CombUnipotent.Howe.DualGraph

/-!
# The smooth transpose

Invariance and the graph projection construct the transpose on the
whole prescribed smooth dual. Its defining identity determines it.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary MeasureTheory QuotientDual
open scoped Classical
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace Contragredient

variable {A : ClassicalGroup} {d : A.CoverData} {X Y U V : Action A.G}
  {J : Pairing X.V U.V} {B : Pairing Y.V V.V}
  (a : Contragredient d (operators X) (operators U) J)
  (b : Contragredient d (operators Y) (operators V) B)
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)

def transpose (a : Contragredient d (operators X) (operators U) J)
    (b : Contragredient d (operators Y) (operators V) B)
    (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f) : V.V →L[ℂ] U.V where
  toFun v := (transpose_exists a b f hf v).choose
  map_add' := by
    intro v w
    refine dual_separates (fun x ↦ ?_) a
    rw [(transpose_exists a b f hf (v+w)).choose_spec,map_add,map_add,
      (transpose_exists a b f hf v).choose_spec,(transpose_exists a b f hf w).choose_spec]
  map_smul' := by
    intro c v
    refine dual_separates (fun x ↦ ?_) a
    rw [(transpose_exists a b f hf (c • v)).choose_spec,map_smul,map_smul,
      (transpose_exists a b f hf v).choose_spec]
    rfl
  cont := by
    obtain ⟨hs,ho⟩ := graph_first a b f hf
    apply (ho.isQuotientMap (continuous_fst.comp continuous_subtypeVal) hs).continuous_iff.mpr
    have e : (fun z : transposeGraph f J B ↦ (transpose_exists a b f hf z.val.1).choose) =
        (fun z ↦ z.val.2) :=
      funext fun z ↦ dual_separates (fun x ↦
        ((transpose_exists a b f hf z.val.1).choose_spec x).trans (z.prop x).symm) a
    change Continuous (fun z : transposeGraph f J B ↦ (transpose_exists a b f hf z.val.1).choose)
    rw [e]
    exact continuous_snd.comp continuous_subtypeVal

theorem transpose_pair (x : X.V) (v : V.V) :
    J x (a.transpose b f hf v) = B (f x) v :=
  (transpose_exists a b f hf v).choose_spec x

theorem transpose_unique (g : V.V →L[ℂ] U.V)
    (hg : ∀ x v, J x (g v) = B (f x) v) : g = a.transpose b f hf := by
  ext v
  exact dual_separates (fun x ↦ (hg x v).trans (a.transpose_pair b f hf x v).symm) a

theorem transpose_intertwines : V.Intertwines U (a.transpose b f hf) := by
  intro g v
  refine dual_separates (fun x ↦ ?_) a
  have h : (v,a.transpose b f hf v) ∈ transposeGraph f J B :=
    fun x ↦ a.transpose_pair b f hf x v
  exact (a.transpose_pair b f hf x (V.act g v)).trans
    (graph_stable a b f hf g v _ h x).symm

end Contragredient
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

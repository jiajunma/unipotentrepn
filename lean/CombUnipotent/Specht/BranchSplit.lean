import CombUnipotent.Specht.RenameLabel
import CombUnipotent.CountingProof.SymmetricMetric

/-! # The two characters over a diagonal bipartition and their eta test -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl
variable {I K V : Type} [Fintype I] [Fintype K] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ (Perm I) V} (M : Metric ρ)

def packet (a : ℂ) : FDRep ℂ (even (Doubled I)) :=
  FDRep.of (V := M.part a) (M.summand a)

abbrev piece (a : ℂ) : Representation ℂ (even (Doubled I)) (packet M a).V := (packet M a).ρ

theorem trace_split {A B : Submodule ℂ V} (h : IsCompl A B) (f : End ℂ V)
    (ha : A ∈ f.invtSubmodule) (hb : B ∈ f.invtSubmodule) :
    LinearMap.trace ℂ V f = LinearMap.trace ℂ A (f.restrict ha) +
      LinearMap.trace ℂ B (f.restrict hb) := by
  rw [← LinearMap.trace_conj' (N := A × B) _ (Submodule.prodEquivOfIsCompl _ _ h).symm,
    Submodule.conj_symm_prodEquivOfIsCompl_eq_prodMap_restrict h ha hb,
    LinearMap.trace_prodMap' (M := A) (N := B)]

theorem sum_summands (g : even (Doubled I)) :
    (frames ρ ρ).character g.val =
      (piece M 1).character g + (piece M (-1)).character g := by
  change LinearMap.trace ℂ (Paired.model ρ ρ) (action ρ ρ g.val) = _
  exact trace_split M.split _ (fun _ h ↦ M.part_even h g.prop) (fun _ h ↦ M.part_even h g.prop)

variable (d : K ≃ Doubled I)

/-- The two branches are defined by the exchange on the paired model.
The choice of metric scales the contravariant pairing on both sides. -/
def branch (a : ℂ) : Representation ℂ (even K) (packet M a).V :=
  (piece M a).comp (evenCongr d).toMonoidHom

theorem branch_trace (a : ℂ) (g : even K) :
    (branch M d a).character g = (piece M a).character (evenCongr d g) := rfl

theorem branch_simple [Nonempty I] [ρ.IsIrreducible] (a : ℂ) (ha : a = 1 ∨ a = -1) :
    (branch M d a).IsIrreducible := by
  refine simple_reindex (evenCongr d) (piece M a) ?_
  rcases ha with rfl|rfl
  · exact M.simple_summands.1
  · exact M.simple_summands.2

def testH (d : K ≃ Doubled I) : H I →* even K :=
  (evenCongr d).symm.toMonoidHom.comp (intoEven I)

theorem branch_test (a : ℂ) :
    inducedMultiplicity (testH d) eta (branch M d a) =
      inducedMultiplicity (intoEven I) eta (piece M a) := by
  apply Nat.cast_injective (R := ℂ)
  rw [mean_mult,mean_mult]
  simp only [branch_trace,testH,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]

theorem branch_eta [ρ.IsIrreducible] :
    inducedMultiplicity (testH d) eta (branch M d 1) = 1 ∧
    inducedMultiplicity (testH d) eta (branch M d (-1)) = 0 := by
  rw [branch_test,branch_test]
  exact M.eq_8_16

theorem branch_separate [ρ.IsIrreducible] :
    IsEmpty ((branch M d 1).Equiv (branch M d (-1))) := by
  constructor
  intro h
  have he := mult_same_char (testH d) eta _ _ (char_iso h)
  rw [(branch_eta M d).1,(branch_eta M d).2] at he
  exact one_ne_zero he

variable {n : ℕ} (e : Fin n ⊕ Fin n ≃ K) (p : Nat.Partition n)

def youngMetric (p : Nat.Partition n) : Metric (young p) := by
  let := specht_irreducible (partitionTableau p)
  exact (symmetric_metric (young p)).some

theorem branch_split (d : K ≃ Doubled (Fin n)) (g : even K) :
    (evenLabel e p p).character g =
      (branch (youngMetric p) d 1).character g + (branch (youngMetric p) d (-1)).character g := by
  rw [branch_trace,branch_trace,← sum_summands]
  change (bi e (pairYoung p p)).character g.val = (frames _ _).character (rename d g.val)
  rw [← bi_rename e d,← frame_character (e.trans d)]

end BMSZ.Counting.Wreath

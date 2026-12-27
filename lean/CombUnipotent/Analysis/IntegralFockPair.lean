import CombUnipotent.Analysis.IntegralFockRaising

/-! # The map of associated gradeds on every polynomial and source symbol -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {ι : Type*} [Algebra (Poly W) (Pol ι)] {q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y}

namespace Raising
variable (B : Raising F q W)

def sequence (d : ℕ) (p : Slot ι d) (z : F.sections) : B.layers.sections :=
  ⟨fun n ↦ q p.val (z.val (n-d/2)),by
    constructor
    · intro n
      by_cases hn : d/2 ≤ n
      · exact slot_mem F q p ⟨_,z.property.1 (n-d/2)⟩ (by omega)
      simp only [Nat.sub_eq_zero_of_le (le_of_not_ge hn),F.degree_zero,map_zero]
      exact Submodule.zero_mem _
    obtain ⟨m,hm⟩ := z.property.2
    exact ⟨m+d/2,fun n hn ↦ by dsimp only; rw [hm _ (by omega),map_zero]⟩⟩

def shift (d : ℕ) : Slot ι d →ₗ[ℂ] F.sections →ₗ[ℂ] B.layers.sections :=
  LinearMap.mk₂ ℂ (B.sequence d)
    (by intros; apply Subtype.ext; funext n; simp [sequence])
    (by intros; apply Subtype.ext; funext n; simp [sequence])
    (by intros; apply Subtype.ext; funext n; simp [sequence])
    (by intros; apply Subtype.ext; funext n; simp [sequence])

theorem lower (d : ℕ) (p : Slot ι d) : F.lower ≤ B.layers.lower.comap (B.shift d p) := by
  intro z hz n
  change q p.val (z.val (n+1-d/2)) ∈ level F q n
  by_cases hn : d/2 ≤ n
  · rw [show n+1-d/2 = n-d/2+1 by omega]
    exact slot_mem F q p ⟨_,hz (n-d/2)⟩ (by omega)
  rw [Nat.sub_eq_zero_of_le (show n+1 ≤ d/2 by omega),F.degree_zero,map_zero]
  exact Submodule.zero_mem _

def onSlot (d : ℕ) : Slot ι d →ₗ[ℂ] F.Gr →ₗ[ℂ] B.layers.Gr where
  toFun p := F.lower.mapQ B.layers.lower (B.shift d p) (B.lower d p)
  map_add' p p' := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
    change B.layers.lower.mkQ (B.shift d (p+p') z) =
      B.layers.lower.mkQ (B.shift d p z) + B.layers.lower.mkQ (B.shift d p' z)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' c p := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
    change B.layers.lower.mkQ (B.shift d (c • p) z) = c • B.layers.lower.mkQ (B.shift d p z)
    rw [map_smul,LinearMap.smul_apply,map_smul]

def pair : Pol ι →ₗ[ℂ] F.Gr →ₗ[ℂ] B.layers.Gr := combine B.onSlot

def pure {d m : ℕ} (p : Slot ι d) (x : F.space m) : B.layers.space (d/2+m) :=
  ⟨q p.val x.val,slot_mem F q p x le_rfl⟩

theorem pair_term {d m : ℕ} (p : Slot ι d) (x : F.space m) :
    B.pair p.val (F.term m x) = B.layers.term (d/2+m) (B.pure p x) := by
  rw [pair,combine_slot]
  apply congrArg B.layers.lower.mkQ
  apply Subtype.ext
  funext n
  change q p.val ((F.pureSection m x).val (n-d/2)) =
    (if n = d/2+m then q p.val x.val else 0)
  by_cases h : n = d/2+m
  · subst n
    simp [Layers.pureSection]
  by_cases h' : n-d/2 = m
  · rw [show n-d/2 = 0 by omega,F.degree_zero,map_zero,ite_eq_right h]
  simp [Layers.pureSection,h,h']

end Raising
end BMSZ.Analysis.SectionTen.Moment.Fock

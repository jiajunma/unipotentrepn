import CombUnipotent.Theory.GoodSingletonTheta

/-! # Howe multiplicity at the pair of trivial groups -/

noncomputable section

namespace BMSZ.Theory.GoodSingleton
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds GoodParameter
open Analysis.Heisenberg Analysis.SectionTen

theorem simple {G : Type} [Group G] (χ : G →* ℂ) : (GLUnitary.line χ).Simple :=
  ⟨inferInstanceAs (Nontrivial ℂ),fun V _ _ ↦
    IsSimpleOrder.eq_bot_or_eq_top (α := Submodule ℂ ℂ) V⟩

variable (P : GoodCoinvariant.Pair) [Subsingleton P.source.G] [Subsingleton P.target.G]

/-- For trivial groups a continuous functional gives a joint map
between the trivial lines. -/
def joint (u : P.W.V →L[ℂ] ℂ) :
    P.Joint (GLUnitary.line 1) (GLUnitary.line 1) where
  B := LinearMap.mk₂ ℂ (M := ℂ) (Pₗ := ℂ) (fun (c : ℂ) w ↦ c * u w)
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ by rw [map_add,mul_add])
    (fun _ _ _ ↦ by rw [map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm])
  continuous := show Continuous (fun v : ℂ × P.W.V ↦ v.1 * u v.2) from
    continuous_fst.mul (u.continuous.comp continuous_snd)
  equivariant g h x w := by
    rw [Subsingleton.elim g 1,Subsingleton.elim h 1,
      show ((1 : P.target.G),(1 : P.source.G)) = 1 from rfl,map_one,map_one,map_one]
    rfl

variable {P} (m : P.Howe)
  (hs : GLUnitary.line 1 ∈ P.source.cw) (ht : GLUnitary.line 1 ∈ P.target.cw)
include m hs ht

theorem multiple (u v : P.W.V →L[ℂ] ℂ) (w : P.W.V) (hw : u w = 1) :
    ∃ c : ℂ, ∀ x, v x = c * u x := by
  have hn : ∃ a b, (joint P u).B a b ≠ 0 :=
    ⟨(1 : ℂ),w,show 1 * u w ≠ 0 by rw [hw,mul_one]; exact one_ne_zero⟩
  obtain ⟨c,hc⟩ := m.multiplicity hs (simple _) ht (simple _) (joint P u) (joint P v) hn
  refine ⟨c,fun x ↦ ?_⟩
  have hv : 1 * v x = c * (1 * u x) := hc (1 : ℂ) x
  simpa only [one_mul] using hv

end BMSZ.Theory.GoodSingleton

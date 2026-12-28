import CombUnipotent.Theory.WavefrontColumnClosure
import CombUnipotent.Analysis.OpenCellCompactExtensionSmooth

/-! # The two compact translations and their common support -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.QuotientDual
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G}

def move (z : K × K) (x : G) := z.1.val * x * z.2.val⁻¹

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem move_mul (z w : K × K) (x : G) : move (z*w) x = move z (move w x) := by
  simp only [move,Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul,mul_inv_rev,mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem move_one (x : G) : move (1 : K × K) x = x := by simp [move]

theorem move_continuous : Continuous (Function.uncurry (move (K := K))) := by
  unfold Function.uncurry move
  fun_prop

theorem common_support [CompactSpace K] {f : G → ℂ} (hs : HasCompactSupport f) :
    ∃ S : Set G, IsCompact S ∧ ∀ x ∉ S, ∀ z : K × K, f (move z x) = 0 := by
  refine ⟨_,(isCompact_univ.prod hs.isCompact).image (move_continuous (K := K)),?_⟩
  intro x hx z
  by_contra hn
  apply hx
  refine ⟨(z⁻¹,move z x),⟨Set.mem_univ _,subset_tsupport f hn⟩,?_⟩
  change move z⁻¹ (move z x) = x
  rw [← move_mul,inv_mul_cancel,move_one]

variable [MeasurableSpace G]

def blend (dk : Measure K) (f : G → ℂ) (κ : K × K → ℂ) (x : G) :=
  ∫ z, κ z * f (move z x) ∂dk.prod dk

/-- The test-space convention for ordinary compactly supported smooth functions.
It only mentions functions on one group. -/
def TestConvention (dk : Measure K) (D : CharacterSpace G) : Prop :=
  (∀ f : D.test, ∀ n, Compact.Extension.order {d | Compact.Direction d}
    (fun x ↦ f.val x⁻¹) n) ∧
  ∀ f : D.test, ∀ κ : K × K → ℂ, Continuous κ → FiniteKernel κ →
    blend dk f.val κ ∈ D.test

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column

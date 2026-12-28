import CombUnipotent.Theory.GoodIntegralSchwartzWord

/-! # Order-zero distributions on a translating parameter -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

def split (K : Type) [TopologicalSpace K] [CompactSpace K] :
    C(K × ↥Segment,ℂ) →L[ℂ] C(K,C(↥Segment,ℂ)) where
  toFun := ContinuousMap.curry
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := by
    suffices h : LipschitzWith 1 (ContinuousMap.curry : C(K × ↥Segment,ℂ) → C(K,C(↥Segment,ℂ)))
      from h.continuous
    refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
    simp only [NNReal.coe_one,one_mul]
    refine (ContinuousMap.dist_le dist_nonneg).mpr fun k ↦ ?_
    exact (ContinuousMap.dist_le dist_nonneg).mpr fun t ↦
      ContinuousMap.dist_apply_le_dist (f := f) (g := g) (k,t)

/-- Apply a distribution of order zero in the interval parameter without
changing the weight in the group variable. -/
def contract (G K : Type) [TopologicalSpace G] [TopologicalSpace K] [CompactSpace K]
    (H : Test) : (G →ᵇ C(K × ↥Segment,ℂ)) →L[ℂ] G →ᵇ C(K,ℂ) :=
  ((H.compLeftContinuous ℂ K).comp (split K)).compLeftContinuousBounded G

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : G → ℝ} {f : G → ℂ} {d : ℝ → G}

def path (h : Rapid r f) (hd : Direction d) (g : G) : C(↥Segment,ℂ) :=
  ⟨fun t ↦ f (d t * g),
    h.continuous.comp ((hd.cont.comp continuous_subtypeVal).mul continuous_const)⟩

/-- Stability under pairing the translates with any continuous functional
on the compact interval. -/
theorem Rapid.pair (h : Rapid r f) (hd : Direction d) (H : Test) :
    Rapid r (fun g ↦ H (path h hd g)) := by
  intro E _ _ _ K _ _ u hu n
  have ha : Continuous (fun z : K × ↥Segment ↦ d z.2) :=
    hd.cont.comp (continuous_subtypeVal.comp continuous_snd)
  have hu' : Word (fun x (z : K × ↥Segment) ↦ d z.2 * u x z.1) :=
    (Word.compact _ ha).mul (hu.change (ContinuousLinearMap.id ℝ E) continuous_fst)
  obtain ⟨v,hv,he⟩ := h E _ _ hu' n
  refine ⟨(contract G K H) ∘ v,((contract G K H).restrictScalars ℝ).contDiff.comp hv,?_⟩
  intro x g k
  change H ((v x g).curry k) = _
  have e : (v x g).curry k = (r g : ℂ)^n • path h hd (u x k * g) := by
    ext t
    change v x g (k,t) = (r g : ℂ)^n * f (d t * (u x k * g))
    rw [he,mul_assoc]
  rw [e,map_smul,smul_eq_mul]

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional

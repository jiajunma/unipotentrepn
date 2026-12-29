import CombUnipotent.Analysis.NativeRallisBlockSeed

/-! # Translation and the reciprocal principal series -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional.OnBlocks

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind}
  {F : BlockRow A U R s}
  {u : F.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

namespace CompactSeed

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [CompleteSpace E]
  (S : CompactSeed u ψ E) (hψ : Continuous ψ)

include hψ in
theorem linear (g : R.G) :
    ∃ T : E →L[ℂ] E, ∀ (x : E) a, S.compact (T x) a = S.value x (R.native.K.subtype a * g) := by
  choose z hz using fun x ↦ S.exists_translation hψ x g
  have h (x : E) (a : R.native.K) := (S.eval (R.native.K.subtype a * g)).choose_spec x
  let T : E →ₗ[ℂ] E :=
    { toFun := z
      map_add' := fun x y ↦ S.inj <| ContinuousMap.ext fun a ↦ by
        rw [map_add,add_apply,hz,hz,hz,← h,← h,← h,map_add]
      map_smul' := fun c x ↦ S.inj <| ContinuousMap.ext fun a ↦ by
        rw [map_smul,smul_apply,hz,hz,← h,← h,map_smul]
        rfl }
  have : BaireSpace E := frechet_baire _
  have hc : Continuous T := by
    apply QuotientDual.continuous_of_graph
    intro x y w hx hy
    apply S.inj
    ext a
    obtain ⟨e,he⟩ := S.eval (R.native.K.subtype a * g)
    have ht := ((ContinuousMap.evalCLM ℂ a).comp S.compact).continuous.tendsto y
    have h₁ : Tendsto (fun n ↦ S.compact (T (w n)) a) atTop (𝓝 (S.compact y a)) :=
      ht.comp hy
    rw [show S.compact (T x) a = e x from (hz x a).trans (he x).symm]
    exact tendsto_nhds_unique ((e.continuous.tendsto _).comp hx)
      (h₁.congr' (Eventually.of_forall fun n ↦ (hz (w n) a).trans (he _).symm))
  exact ⟨⟨T,hc⟩,hz⟩

def move (g : R.G) : E →L[ℂ] E :=
  (S.linear hψ g).choose

theorem compact_move (g : R.G) (x : E) (a : R.native.K) :
    S.compact (S.move hψ g x) a = S.value x (R.native.K.subtype a * g) :=
  (S.linear hψ g).choose_spec x a

theorem move_apply (g : R.G) (x : E) (t : R.G) :
    S.value (S.move hψ g x) t = S.value x (t*g) := by
  obtain ⟨p,a,rfl⟩ := u.frame.native.decompose t
  rw [S.formula,S.compact_move,mul_assoc,S.left]

end CompactSeed

namespace CompactSeed

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [CompleteSpace E] [T2Space E]
  (S : CompactSeed u ψ E) (hψ : Continuous ψ)

/-- The whole group action is forced by its transformation formula. -/
def action : R.G →* (E →L[ℂ] E) where
  toFun := S.move hψ
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply S.inj
    ext a
    change S.compact (S.move hψ 1 x) a = S.compact x a
    rw [compact_move,mul_one,base]
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    apply S.inj
    ext a
    change S.compact (S.move hψ (g*h) x) a = S.compact (S.move hψ g (S.move hψ h x)) a
    rw [compact_move,compact_move,move_apply,mul_assoc]

def model : Sections R := ⟨E,S.action hψ⟩

def series : ScalarSection u ψ (S.model hψ) where
  compact := S.compact
  inj := S.inj
  full := S.full
  formula x t b := by
    change E at x
    change S.compact (S.move hψ (t.val * R.native.K.subtype b) x) 1 =
      _ * S.compact x b
    rw [compact_move,map_one,one_mul,formula]

end CompactSeed

/-- In particular the reciprocal series exists, including in both
nonunitary quaternionic cases. -/
theorem reciprocal_exists (S : ScalarSection u ψ L) (hψ : Continuous ψ) :
    ∃ L' : Sections R, Nonempty (ScalarSection u (reciprocal ψ) L') := by
  have hc : Continuous (reciprocal ψ) := hψ.comp continuous_inv
  exact ⟨_,⟨(dualSeed S hψ).series hc⟩⟩

end Directional.OnBlocks
end BMSZ.Theory.GoodIntegral

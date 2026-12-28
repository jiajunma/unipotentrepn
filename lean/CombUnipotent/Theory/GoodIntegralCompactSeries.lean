import CombUnipotent.Theory.GoodIntegralCompactOperator

/-! # The action and normalized series determined by a compact seed -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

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

omit [T2Space E] in
theorem unique {π : R.G →* (E →L[ℂ] E)}
    (hp : ∀ (x : E) (p : u.frame.native.large) (b : R.native.K),
      S.compact (π (p.val * R.native.K.subtype b) x) 1 = u.frame.native.char ψ p * S.compact x b) :
    π = S.action hψ := by
  have hj (x : E) (b : R.native.K) : S.compact (π (R.native.K.subtype b) x) 1 =
      S.compact x b := by
    simpa using hp x 1 b
  have hv (x : E) (g : R.G) : S.compact (π g x) 1 = S.value x g := by
    obtain ⟨p,a,rfl⟩ := u.frame.native.decompose g
    rw [hp,formula]
  apply MonoidHom.ext
  intro g
  apply ContinuousLinearMap.ext
  intro x
  apply S.inj
  ext b
  change S.compact (π g x) b = S.compact (S.move hψ g x) b
  rw [compact_move,← hv,map_mul]
  exact (hj _ _).symm

end CompactSeed

/-- In particular the reciprocal series exists, including in both
nonunitary quaternionic cases. -/
theorem reciprocal_exists (S : ScalarSection u ψ L) (hψ : Continuous ψ) :
    ∃ L' : Sections R, Nonempty (ScalarSection u (reciprocal ψ) L') := by
  have hc : Continuous (reciprocal ψ) := hψ.comp continuous_inv
  exact ⟨_,⟨(dualSeed S hψ).series hc⟩⟩

end Directional

end BMSZ.Theory.GoodIntegral

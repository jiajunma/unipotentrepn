import CombUnipotent.Analysis.NativeRallisBlockSections

/-! # Restriction and derivatives on compact lines -/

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

/-- Continuity of each real orbit and existence of the pointwise
compact derivative as a smooth section. -/
structure CompactTest (S : ScalarSection u ψ L) : Prop where
  lines : ∀ d : ℝ → R.G, Direction d → ∀ x, Continuous (fun t ↦ L.τ (d t) x)
  pointwise : ∀ d : ℝ → R.G, Direction d → ∀ x, ∃ y, ∀ k,
    HasDerivAt (fun t ↦ S.compact (L.τ (d t) x) k) (S.compact y k) 0

def atGroup (S : ScalarSection u ψ L) (g : R.G) : L.X →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ (1 : R.native.K)).comp (S.compact.comp (L.τ g))

theorem atGroup_apply (S : ScalarSection u ψ L) (g : R.G) (x : L.X) :
    atGroup S g x = S.compact (L.τ g x) 1 := rfl

theorem CompactTest.evaluation {S : ScalarSection u ψ L} (h : CompactTest S) :
    Evaluation (atGroup S) L.τ where
  separates x y e := by
    apply S.inj
    ext k
    simpa only [atGroup_apply,S.translate] using e (R.native.K.subtype k)
  moves i g := ⟨i*g,fun x ↦ by rw [atGroup_apply,atGroup_apply,map_mul]; rfl⟩
  lines := h.lines
  pointwise d hd x := by
    obtain ⟨y,hy⟩ := h.pointwise d hd x
    refine ⟨y,fun g ↦ ?_⟩
    obtain ⟨p,k,rfl⟩ := u.frame.native.decompose g
    simp only [atGroup_apply,S.formula]
    exact (hy k).const_mul _

theorem CompactTest.first {S : ScalarSection u ψ L} (h : CompactTest S) :
    InfinitesimalAction L.τ := h.evaluation.first

variable (S : ScalarSection u ψ L)

def characterValue (u : F.Coordinates) (ψ : u.frame.native.large →* ℂ) (t : R.G) : ℂ :=
  if h : t ∈ u.frame.native.large then u.frame.native.char ψ ⟨t,h⟩ else 0

theorem characterValue_on (t : u.frame.native.large) :
    characterValue u ψ t = u.frame.native.char ψ t :=
  dite_eq_left t.prop

/-- The two restrictions in the open-cell comparison both come from
one scalar function on the large group. -/
def scalarValues : Values u.frame.native.large R.native.K.subtype F.ι S.compact
    (fun x h ↦ atGroup S (F.ι h) x) where
  value x g := atGroup S g x
  scalar := characterValue u ψ
  left t ht x g := by
    obtain ⟨p,a,rfl⟩ := u.frame.native.decompose g
    let v : u.frame.native.large := ⟨t,ht⟩
    change atGroup S (v.val * (p.val * _)) x = characterValue u ψ v * atGroup S _ x
    rw [← mul_assoc,← Subgroup.coe_mul,atGroup_apply,atGroup_apply,
      S.formula,S.formula,characterValue_on,map_mul,mul_assoc]
  compact x a := S.translate _ _
  target _ _ := rfl

theorem scalarValues_right (g : R.G) (x : L.X) (t : R.G) :
    (scalarValues S).value (L.τ g x) t = (scalarValues S).value x (t*g) := by
  change atGroup S t (L.τ g x) = atGroup S (t*g) x
  rw [atGroup_apply,atGroup_apply,map_mul]
  rfl

theorem scalarValues_injective : Function.Injective (scalarValues S).value := by
  intro x y h
  apply S.inj
  ext a
  rw [← (scalarValues S).compact,← (scalarValues S).compact,h]

variable {C : CompactCoordinates R.native.K} (S : ScalarSection u ψ L)

def JointAction (C : CompactCoordinates R.native.K) (S : ScalarSection u ψ L) : Prop :=
  ∀ d : ℝ → R.G, Direction d → ∀ x, Joint C (fun k t ↦ S.compact (L.τ (d t) x) k)

theorem JointAction.compact (h : JointAction C S) : CompactTest S where
  pointwise d hd x := (h d hd x).at_time_zero S.inj S.full
  lines d hd x := by
    have he : ContinuousAt (fun s ↦ L.τ (d s) x) 0 := (h d hd x).at_zero S.inj S.full
    rw [continuous_iff_continuousAt]
    intro t
    have a := (L.τ (d t)).continuous.continuousAt.comp (he.comp_of_eq
      (continuous_id.sub (continuous_const (y := t))).continuousAt (sub_self t))
    apply a.congr_of_eventuallyEq
    filter_upwards with s
    change L.τ (d s) x = L.τ (d t) (L.τ (d (s-t)) x)
    change L.τ (d s) x = (L.τ (d t) * L.τ (d (s-t))) x
    rw [← map_mul,← hd.add,add_sub_cancel]

end Directional.OnBlocks
end BMSZ.Theory.GoodIntegral

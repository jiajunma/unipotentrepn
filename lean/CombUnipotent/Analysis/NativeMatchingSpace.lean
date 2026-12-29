import CombUnipotent.Analysis.NativeBar
import CombUnipotent.Analysis.NativeFullAdmissible

/-! # The common domain of the two realizations of dual vectors -/

noncomputable section
namespace BMSZ.Analysis.Positive.Matching
open SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar QuotientDual
open scoped ComplexConjugate

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  (F : Form E) (J : Pairing E V)

/-- The graph uses the original product topology. No continuity of
a comparison in the source topology is presumed. -/
def domain : Submodule ℂ (E × Bar V) where
  carrier := {z | ∀ y, F z.1 y = J y (ofBar z.2)}
  zero_mem' := by intro y; simp
  add_mem' := by
    intro a b ha hb y
    simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, ha y, hb y]
  smul_mem' := by
    intro c a ha y
    simp only [Prod.smul_fst, Prod.smul_snd, map_smulₛₗ, LinearMap.smul_apply, ha y, RingHom.id_apply]

def first : domain F J →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E (Bar V)).comp (domain F J).subtypeL

def second : domain F J →L⋆[ℂ] V :=
  ofBar.comp ((ContinuousLinearMap.snd ℂ E (Bar V)).comp (domain F J).subtypeL)

theorem represents (w : domain F J) (y : E) : F (first F J w) y = J y (second F J w) :=
  w.prop y

variable {F J} {G : Type} [Group G] {π : G →* (E →L[ℂ] E)} {σ : G →* (V →L[ℂ] V)}

theorem first_injective (b : QuotientDual.Paired π σ J) : Function.Injective (first F J) := by
  intro x y h
  apply Subtype.ext
  refine Prod.ext h (show second F J x = second F J y from ?_)
  apply b.ext
  intro u
  rw [← represents, ← represents, h]

variable (b : QuotientDual.Paired π σ J) (U : UnitaryForm (fun g ↦ π g) F)
include b U in
theorem stable (g : G) (w : domain F J) :
    (π g w.val.1, conjugateAction σ g w.val.2) ∈ domain F J := by
  intro y
  change F (π g w.val.1) y = J y (σ g (ofBar w.val.2))
  rw [b.adjoint, ← w.prop]
  have h : π g (π g⁻¹ y) = y := by
    change (π g * π g⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  exact (congrArg (F (π g w.val.1)) h.symm).trans (U.invariant g _ _)

def action (b : QuotientDual.Paired π σ J) (U : UnitaryForm (fun g ↦ π g) F) :
    G →* (domain F J →L[ℂ] domain F J) where
  toFun g := {
    toFun := fun w ↦ ⟨_, stable b U g w⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    map_smul' := by
      intro c x
      apply Subtype.ext
      simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd, map_smul,
        RingHom.id_apply, Prod.smul_mk]
    cont := by
      apply Continuous.subtype_mk
      exact ((π g).continuous.comp continuous_subtypeVal.fst).prodMk
        ((conjugateAction σ g).continuous.comp continuous_subtypeVal.snd) }
  map_one' := by
    apply ContinuousLinearMap.ext
    intro w
    apply Subtype.ext
    change (π 1 _, conjugateAction σ 1 _) = w.val
    rw [map_one, map_one]
    rfl
  map_mul' g t := by
    apply ContinuousLinearMap.ext
    intro w
    apply Subtype.ext
    change (π (g*t) _, conjugateAction σ (g*t) _) = _
    rw [map_mul, map_mul]
    rfl

theorem first_action (g : G) (w : domain F J) :
    first F J (action b U g w) = π g (first F J w) := rfl

theorem strong [TopologicalSpace G] (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hσ : ∀ v, Continuous fun g ↦ σ g v) (w : domain F J) :
    Continuous (fun g ↦ action b U g w) :=
  ((hπ w.val.1).prodMk (toBar.continuous.comp (hσ (ofBar w.val.2)))).subtype_mk
    (fun g ↦ stable b U g w)

end BMSZ.Analysis.Positive.Matching

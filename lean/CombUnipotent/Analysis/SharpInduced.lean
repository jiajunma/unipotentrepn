import CombUnipotent.Analysis.SharpPrincipalModel

/-! # The induced action on left-invariant compact sections -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open BMSZ.Analysis.Positive BMSZ.Analysis.Positive.ClassicalRoots
open SectionTen.InductionStep Principal.Model
variable (A : ClassicalGroup) {s : ℝ}

open QuotientDual

def compactLevi : Subgroup (compactPart A) := by
  have := A.native.model.count
  exact levi A.native.model.presentation

def fixed : Submodule ℂ (Sections A) := Frame.sections (compactLevi A)

theorem fixed_stable (s : ℝ) (x : A.G) (f : fixed A) : principal A s x f.val ∈ fixed A := by
  have := A.native.model.count
  exact levi_stable A.native.model.presentation s (A.native.cover.proj x) f.property

def induced (A : ClassicalGroup) (s : ℝ) : A.G →* (fixed A →L[ℂ] fixed A) where
  toFun x := ((principal A s x).comp (fixed A).subtypeL).codRestrict _ (fixed_stable A s x)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    change principal A s 1 _ = f.val
    rw [map_one]
    rfl
  map_mul' x y := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    change principal A s (x*y) _ = principal A s x (principal A s y f.val)
    rw [map_mul]
    rfl

def inducedPairing : Pairing (fixed A) (fixed A) :=
  (((dualPairing A).comp (fixed A).subtype).flip.comp (fixed A).subtype).flip

def inducedModel (s : ℝ) :
    SphericalModel A s (induced A s) (inducedPairing A) where
  i := (fixed A).subtypeL
  j := (fixed A).subtypeL
  coeff _ _ _ := rfl
  cont f := (principal_continuous A s f.val).subtype_mk (fun x ↦ fixed_stable A s x f)
  one := ⟨⟨1,Frame.one_mem _⟩,⟨1,Frame.one_mem _⟩,rfl,rfl⟩

theorem induced_paired (s : ℝ) :
    QuotientDual.Paired (induced A s) (induced A (2-s)) (inducedPairing A) := by
  have h := principal_paired A s
  constructor
  · have hc : Continuous (fun z : fixed A × fixed A ↦ (z.1.val,z.2.val)) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
    have hw := h.continuous.comp hc
    change Continuous (fun z : fixed A × fixed A ↦ dualPairing A z.1.val z.2.val)
    exact hw
  · intro x hx
    apply Subtype.ext
    by_contra hx'
    have hh := Frame.detects (haarK A) x.val hx'
    have he := hx ⟨star x.val,Frame.dual_mem x.property⟩
    change Frame.pair (haarK A) x.val (star x.val) = 0 at he
    rw [he] at hh
    exact lt_irrefl _ hh
  · intro x hx
    apply Subtype.ext
    by_contra hx'
    have hh := Frame.detects (haarK A) x.val hx'
    have he : Frame.pair (haarK A) x.val (star x.val) = Frame.pair (haarK A) (star x.val) x.val :=
      integral_congr_ae (Filter.Eventually.of_forall fun k ↦ mul_comm _ _)
    have h₀ := hx ⟨star x.val,Frame.dual_mem x.property⟩
    change Frame.pair (haarK A) (star x.val) x.val = 0 at h₀
    rw [he,h₀] at hh
    exact lt_irrefl _ hh
  · intro g x y
    exact h.adjoint g x.val y.val

end BMSZ.Analysis.Sharp

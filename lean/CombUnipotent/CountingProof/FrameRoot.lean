import CombUnipotent.CountingProof.FrameFactor
import CombUnipotent.CountingProof.ContinuousRoots

/-! # The normalized square root of the positive-frame determinant

The normalization uses the standard frame. It is constant on changes
of basis and continuous jointly in a group element and a positive frame.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

def family (s : GroupLabel) (u : I × group s × Frame s) : ℂ :=
  ratio u.2.1 (shrink u.1 u.2.2)

theorem family_lift (s : GroupLabel) :
    ∃ r : I × group s × Frame s → ℂ, Continuous r ∧ (∀ u, r u ^ 2 = family s u) ∧
      (∀ a, r (0, a) = 1) :=
  roots_exist (family s)
    (ratio_cont (continuous_fst.comp continuous_snd)
      (shrink_cont continuous_fst (continuous_snd.comp continuous_snd)))
    (fun _ ↦ ratio_ne _ _) (fun _ ↦ ratio_zero _ _)

def pathRoot (s : GroupLabel) := Classical.choose (family_lift s)

theorem pathRoot_cont (s : GroupLabel) : Continuous (pathRoot s) :=
  (Classical.choose_spec (family_lift s)).1

theorem pathRoot_square (g : group s) (X : Frame s) (t : I) :
    pathRoot s (t, g, X) ^ 2 = ratio g (shrink t X) :=
  (Classical.choose_spec (family_lift s)).2.1 _

theorem pathRoot_zero (g : group s) (X : Frame s) : pathRoot s (0, g, X) = 1 :=
  (Classical.choose_spec (family_lift s)).2.2 _

theorem pathRoot_ne (g : group s) (X : Frame s) (t : I) : pathRoot s (t, g, X) ≠ 0 := by
  intro h
  exact ratio_ne g (shrink t X) (by rw [← pathRoot_square, h, zero_pow (by decide)])

def root (g : group s) (X : Frame s) : ℂ := pathRoot s (1, g, X)

theorem root_square (g : group s) (X : Frame s) : root g X ^ 2 = factor g X / base g := by
  rw [root, pathRoot_square, shrink_one]
  rfl

theorem root_ne (g : group s) (X : Frame s) : root g X ≠ 0 := pathRoot_ne g X 1

theorem root_cont {E : Type*} [TopologicalSpace E] {g : E → group s} {X : E → Frame s}
    (hg : Continuous g) (hx : Continuous X) : Continuous fun u ↦ root (g u) (X u) :=
  (pathRoot_cont _).comp (continuous_const.prodMk (hg.prodMk hx))

theorem lift_end (g : group s) (X : Frame s) {r : I → ℂ} (hc : Continuous r)
    (hs : ∀ t, ratio g (shrink t X) = r t ^ 2) (h0 : r 0 = 1) : root g X = r 1 := by
  have he : (fun t ↦ pathRoot s (t, g, X)) = r :=
    roots_unique ((pathRoot_cont s).comp (continuous_id.prodMk continuous_const)) hc
      (pathRoot_ne g X) (fun t ↦ (pathRoot_square g X t).trans (hs t)) 0
      ((pathRoot_zero g X).trans h0.symm)
  exact congrFun he 1

theorem root_origin (g : group s) : root g (origin s) = 1 := by
  refine lift_end g _ (r := fun _ ↦ 1) continuous_const ?_ rfl
  intro t
  rw [shrink_origin, ratio_origin, one_pow]

theorem root_one (X : Frame s) : root 1 X = 1 := by
  refine lift_end 1 X (r := fun _ ↦ 1) continuous_const ?_ rfl
  intro t
  rw [ratio, base, factor_one, factor_one, div_one, one_pow]

theorem root_change (g : group s) (X : Frame s) (A : (Square s)ˣ) :
    root g (reframe X A) = root g X := by
  refine lift_end g _ (r := fun t ↦ pathRoot s (t, g, X))
    ((pathRoot_cont s).comp (continuous_id.prodMk continuous_const)) ?_ (pathRoot_zero g X)
  intro t
  rw [pathRoot_square, shrink_reframe, ratio, factor_reframe]
  rfl

end BMSZ.Counting.Metaplectic

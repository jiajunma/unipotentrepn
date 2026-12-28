import CombUnipotent.Analysis.OpenCellRallisSections

/-! # Uniqueness of the Fréchet realization of a normalized scalar section -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

namespace ScalarSection
variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L L' : Sections R}
  (S : ScalarSection u ψ L) (T : ScalarSection u ψ L')

theorem match_compact :
    ∃ e : L.X →L[ℂ] L'.X, ∀ x, T.compact (e x) = S.compact x := by
  have onto (x : L.X) : ∃ y, T.compact y = S.compact x := by
    change S.compact x ∈ Set.range T.compact
    rw [T.range S]
    exact Set.mem_range_self _
  choose e he using onto
  let m : L.X →ₗ[ℂ] L'.X :=
    { toFun := e
      map_add' := fun x y ↦ T.inj (by rw [he,map_add,map_add,he,he])
      map_smul' := fun c x ↦ T.inj (by rw [he,map_smul,map_smul,he]; rfl) }
  have : BaireSpace L.X := frechet_baire _
  have hm : Continuous m := by
    apply continuous_of_graph m
    intro x y z hx hy
    apply T.inj
    have hv := (T.compact.continuous.tendsto y).comp hy
    have hw := (S.compact.continuous.tendsto x).comp hx
    rw [show T.compact (m x) = S.compact x from he x]
    exact tendsto_nhds_unique hw (hv.congr' (Filter.Eventually.of_forall fun i ↦ he (z i)))
  exact ⟨⟨m,hm⟩,he⟩

theorem identify :
    ∃ e : L.X ≃L[ℂ] L'.X, (∀ x, T.compact (e x) = S.compact x) ∧
      ∀ g x, e (L.τ g x) = L'.τ g (e x) := by
  obtain ⟨f,hf⟩ := S.match_compact T
  obtain ⟨h,hh⟩ := T.match_compact S
  let e : L.X ≃L[ℂ] L'.X :=
    { f with
      invFun := h
      left_inv := fun x ↦ S.inj ((hh _).trans (hf x))
      right_inv := fun x ↦ T.inj ((hf _).trans (hh x))
      continuous_toFun := f.continuous
      continuous_invFun := h.continuous }
  refine ⟨e,hf,fun g x ↦ T.inj ?_⟩
  change T.compact (f _) = T.compact _
  rw [hf]
  ext b
  rw [← S.translate,← T.translate]
  change S.compact ((L.τ _ * L.τ g) x) 1 = T.compact ((L'.τ _ * L'.τ g) (f x)) 1
  rw [← map_mul,← map_mul]
  obtain ⟨p,k,hk⟩ := u.frame.native.decompose (R.native.K.subtype b * g)
  rw [hk,S.formula,T.formula,hf]

end ScalarSection

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen

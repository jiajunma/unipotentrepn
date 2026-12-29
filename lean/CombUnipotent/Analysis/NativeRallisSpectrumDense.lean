import CombUnipotent.Analysis.NativeRallisSpectrumProjection

/-! # Detection by the simple compact subspaces -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {V W : Submodule ℂ Y.X}

open Theory.SiegelBarrier (pair definite adjoint)


include S

theorem spans (Z : Submodule ℂ Y.X) (hZ : ∀ V, Simple Y V → V ≤ Z)
    (hs : SiegelBarrier.Stable Y W) (hf : FiniteDimensional ℂ W) : W ≤ Z := by
  by_contra h
  let D := {N : Submodule ℂ Y.X | SiegelBarrier.Stable Y N ∧ FiniteDimensional ℂ N ∧ ¬ N ≤ Z}
  obtain ⟨N,⟨hn,hf,hne⟩,hmin⟩ :=
    (measure (fun N : Submodule ℂ Y.X ↦ finrank ℂ N)).wf.has_min D ⟨W,hs,hf,h⟩
  obtain ⟨V,hv,hs⟩ := Theory.SiegelBarrier.simple_in hn hf
    (fun e ↦ hne (e ▸ bot_le))
  have := hs.finite
  let U := N ⊓ (project S V).ker
  have hu : U < N := by
    refine lt_of_le_not_ge inf_le_left fun he ↦ hs.nonzero (le_bot_iff.mp ?_)
    intro x hx
    have hp : project S V x = 0 := (he (hv hx)).2
    rwa [project_id _ hx] at hp
  have hul : U ≤ Z := by
    by_contra e
    have ha : SiegelBarrier.Stable Y U := fun k x hx ↦
      ⟨hn k x hx.1,ker_stable S hs.stable k x hx.2⟩
    exact hmin U ⟨ha,Submodule.finiteDimensional_of_le hu.le,e⟩
      (Submodule.finrank_lt_finrank_of_lt hu)
  apply hne
  intro x hx
  have hvx := project_mem S (V := V) x
  have hx' : x - project S V x ∈ U := by
    refine ⟨N.sub_mem hx (hv hvx),?_⟩
    change project S V _ = 0
    rw [map_sub,project_id S hvx,sub_self]
  simpa only [sub_add_cancel] using Z.add_mem (hul hx') (hZ V hs hvx)

theorem from_simple (Z : Submodule ℂ Y.X) (hZ : ∀ V, Simple Y V → V ≤ Z)
    (x : Y.X) (hx : FiniteOrbit R.native.K.subtype Y.τ x) : x ∈ Z := by
  let U := Set.range fun k ↦ Y.τ (R.native.K.subtype k) x
  have hs : SiegelBarrier.Stable Y (Submodule.span ℂ U) := by
    intro k y hy
    refine (show Submodule.span ℂ U ≤ (Submodule.span ℂ U).comap (Y.τ k.val).toLinearMap
      from Submodule.span_le.mpr ?_) hy
    rintro _ ⟨a,rfl⟩
    apply Submodule.subset_span
    refine ⟨k*a,?_⟩
    simp only [map_mul]
    rfl
  exact spans S Z hZ hs hx (Submodule.subset_span ⟨1,by simp only [map_one]; rfl⟩)

theorem total (h : CW.ModuleOf R Y.τ) (Z : Submodule ℂ Y.X)
    (hc : IsClosed (Z : Set Y.X)) (hZ : ∀ V, Simple Y V → V ≤ Z) (x : Y.X) : x ∈ Z :=
  closure_minimal (fun _ hx ↦ from_simple S Z hZ _ hx) hc (h.dense x)
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange

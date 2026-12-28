import CombUnipotent.Theory.SiegelOneDual

/-! # Matrix coefficients on a group graph have multiplicity one -/

noncomputable section

namespace BMSZ.Theory.SiegelOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable (hv : TypeOf L χ V) (hf : Equivariant L χ f)
    (hg : Equivariant L χ g) (hn : V.map f ≠ ⊥)

variable (S : ScalarSection u ψ L)

variable {S} (D : Sides S C) (h₁ : V.map f ≤ C.primary) (h₂ : V.map g ≤ C.primary)

include D hv hf

theorem Sides.coefficient (v : V) (φ : Dual ℂ V) (hm : φ ∈ evaluations S χ V f) :
    ∃ w ∈ V.map f, ∀ a (ha : χ a = 1),
      S.compact w a = φ ⟨L.τ (D.side a).val v.val,hv.stable _ (D.inside a ha) _ v.prop⟩ := by
  induction hm using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨t,ht,rfl⟩ := hm
    obtain ⟨j,hj,he⟩ := D.left t ht
    refine ⟨L.τ j.val (f v.val),⟨_,hv.stable _ hj _ v.prop,hf j hj _⟩,?_⟩
    intro a ha
    change _ = S.compact (f (L.τ (D.side a).val v.val)) t
    rw [hf _ (D.inside _ ha),SiegelBarrier.shift,SiegelBarrier.shift,he]
  | zero =>
    exact ⟨0,Submodule.zero_mem _,fun _ _ ↦ by rw [map_zero]; rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨v,hv,he⟩ := hx
    obtain ⟨w,hw,he'⟩ := hy
    exact ⟨v+w,Submodule.add_mem _ hv hw,fun a ha ↦ by
      rw [map_add,add_apply,he a ha,he' a ha]; rfl⟩
  | smul c _ _ hx =>
    obtain ⟨v,hv,he⟩ := hx
    exact ⟨c • v,Submodule.smul_mem _ c hv,fun a ha ↦ by
      rw [map_smul,smul_apply,he a ha]; rfl⟩

include h₁ h₂ hg hn in
theorem Sides.contains : V.map g ≤ V.map f := by
  rintro _ ⟨v,hm,rfl⟩
  have he : ev S V g 1 ∈ evaluations S χ V f := by
    rw [D.full hv hf hn h₁]
    exact Submodule.mem_top
  obtain ⟨w,hw,hx⟩ := D.coefficient hv hf ⟨v,hm⟩ _ he
  have eq : w = g v := by
    apply S.inj
    ext1 a
    by_cases ha : χ a = 1
    · rw [hx _ ha]
      change S.compact (g (L.τ (D.side a).val v)) 1 = _
      rw [hg _ (D.inside a ha),SiegelBarrier.shift,one_mul,D.same]
    rw [D.support _ (h₁ hw) a ha,D.support _ (h₂ (Submodule.mem_map_of_mem hm)) a ha]
  exact eq ▸ hw

omit hv hf in
theorem Sides.multiplicity : C.Multiplicity := by
  intro V hv f g hf hg h₁ h₂ hn
  exact schur hv hf hg hn (D.contains hv hf hg hn h₁ h₂)

end BMSZ.Theory.SiegelOne

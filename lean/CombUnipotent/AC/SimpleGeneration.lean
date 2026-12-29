import CombUnipotent.AC.TranslateInputs
import CombUnipotent.AC.PBWEvaluation
import CombUnipotent.Annihilator.Quotients

/-! # Finite generation and a simple quotient after forgetting the compact action -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

theorem generated_of_hull {B : Submodule ℂ X} (hf : FiniteDimensional ℂ B)
    (hb : M.Stable B) (he : (M.hull B hb).val = ⊤) : AV.Generated M.fibre := by
  obtain ⟨t,ht⟩ := Module.Finite.iff_fg.mp hf
  let S : Set X := {x | ∃ u : algebra Q, ∃ v ∈ t, atVector M v u = x}
  let U := Submodule.span ℂ S
  have hle : B ≤ U := by
    rw [← ht]
    exact Submodule.span_le.mpr fun v hv ↦ Submodule.subset_span
      (show v ∈ S from ⟨1,v,hv,at_one M v⟩)
  have hD (a : matrixLie Q) (x : X) (hx : x ∈ U) : M.D a x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,v,hv,rfl⟩ := hx
      refine Submodule.subset_span (show _ ∈ S from ⟨ι ℂ a * u,v,hv,?_⟩)
      rw [at_mul,M.generator]
      rfl
    | zero => rw [map_zero]; exact U.zero_mem
    | add _ _ _ _ hu hv => rw [map_add]; exact U.add_mem hu hv
    | smul _ _ _ hu => rw [map_smul]; exact U.smul_mem _ hu
  refine ⟨t,?_⟩
  change U = ⊤
  rw [← he]
  apply le_antisymm
  · rw [he]; exact le_top
  change (⨆ n, M.stage B n) ≤ U
  apply iSup_le
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    cases n with
    | zero => exact hle
    | succ n =>
      refine sup_le ih (Submodule.span_le.mpr ?_)
      rintro _ ⟨a,x,hx,rfl⟩
      exact hD a x (ih hx)

theorem Irreducible.generated (h : M.Irreducible) : AV.Generated M.fibre := by
  have := h.1
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  obtain ⟨B,hb,hf,hxB⟩ := M.orbit x
  apply generated_of_hull hf hb
  refine (h.2 _ (M.hull B hb).prop).resolve_left (fun e ↦ hx ?_)
  have hmem : x ∈ (M.hull B hb).val := (le_iSup (M.stage B) 1) hxB
  rwa [e,Submodule.mem_bot] at hmem

theorem Irreducible.simple_image (h : M.Irreducible) : Nonempty (AV.SimpleImage M.fibre) :=
  AV.simpleQuotients _ M.fibre h.1 h.generated

end BMSZ.AC.HC

import CombUnipotent.Analysis.NativeRallisStarOperators

/-! # Scalar action on compact types from countability of the simple subspaces -/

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


def Commutes (Y : Sections R) (T : Y.X →ₗ[ℂ] Y.X) : Prop :=
  ∀ k : R.native.K, ∀ x, T (Y.τ k.val x) = Y.τ k.val (T x)

def CountableTypes (Y : Sections R) : Prop := Set.Countable {V | Simple Y V}

variable {V : Submodule ℂ Y.X} {T : Y.X →ₗ[ℂ] Y.X}
  (hV : Simple Y V) (h : Commutes Y T)

include hV h

theorem simple_image (h₀ : V.map T ≠ ⊥) : Simple Y (V.map T) := by
  have := hV.finite
  refine ⟨?_,inferInstance,h₀,fun W hw hs hn ↦ ?_⟩
  · rintro k _ ⟨x,hx,rfl⟩
    exact ⟨_,hV.stable k x hx,h k x⟩
  apply Submodule.map_le_iff_le_comap.mpr
  let S := V ⊓ W.comap T
  have ha : SiegelBarrier.Stable Y S := by
    intro k x hx
    refine ⟨hV.stable k x hx.1,?_⟩
    change T _ ∈ W
    rw [h]
    exact hs k _ hx.2
  have hb : S ≠ ⊥ := by
    obtain ⟨w,hw',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨x,hx,rfl⟩ := hw hw'
    intro hz
    have hv : x ∈ S := ⟨hx,hw'⟩
    rw [hz,Submodule.mem_bot] at hv
    exact hne (hv ▸ map_zero T)
  exact (hV.simple S inf_le_left ha hb).trans inf_le_right

/-- If there are countably many simple subspaces, two different
parameters give the same image of the simple module. Subtraction
recovers the original subspace. -/
theorem preserves (ha : CountableTypes Y) : ∀ x ∈ V, T x ∈ V := by
  let M (z : ℂ) := T + z • LinearMap.id
  let W (z : ℂ) := V.map (M z)
  have hm (z) : Commutes Y (M z) := by
    intro k x
    change T _ + z • Y.τ k.val x = Y.τ k.val (T x + z • x)
    rw [h,map_add,map_smul]
  have hr : (Set.range W).Countable := by
    apply (Set.Countable.insert (⊥ : Submodule ℂ Y.X) ha).mono
    rintro _ ⟨z,rfl⟩
    exact Set.mem_insert_iff.mpr (or_iff_not_imp_left.mpr fun hz ↦
      simple_image hV (hm z) hz)
  have hn : ¬ Function.Injective W := by
    intro hi
    have hs : (Set.univ : Set ℝ).Countable := by
      apply (hr.preimage (hi.comp Complex.ofReal_injective)).mono
      intro r _
      exact ⟨(r:ℂ),rfl⟩
    exact Set.not_countable_univ hs
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,he,hab⟩ := hn
  have hv : V ≤ W b := by
    intro x hx
    have h₁ : M a x ∈ W b := he ▸ (show M a x ∈ W a from ⟨x,hx,rfl⟩)
    have h₂ : M b x ∈ W b := ⟨x,hx,rfl⟩
    have h₃ : (a-b) • x ∈ W b := by
      rw [show (a-b) • x = M a x - M b x by
        change (a-b) • x = T x + a • x - (T x + b • x)
        rw [sub_smul,add_sub_add_left_eq_sub]]
      exact (W b).sub_mem h₁ h₂
    exact (Submodule.smul_mem_iff _ (sub_ne_zero.mpr hab)).mp h₃
  have hw : Simple Y (W b) :=
    simple_image hV (hm b) (fun e ↦ hV.nonzero (le_bot_iff.mp (e ▸ hv)))
  intro x hx
  have ht := hw.simple V hv hV.stable hV.nonzero
  have hm' : T x + b • x ∈ V := ht (show M b x ∈ W b from ⟨x,hx,rfl⟩)
  simpa only [add_sub_cancel_right] using V.sub_mem hm' (V.smul_mem b hx)

theorem eigen (ha : CountableTypes Y) : ∃ z : ℂ, ∀ x ∈ V, T x = z • x := by
  have := hV.finite
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV.nonzero
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (T.restrict (preserves hV h ha))
  obtain ⟨v,hv,hn⟩ := hz.exists_hasEigenvector
  let W := V ⊓ (T - z • LinearMap.id).ker
  have hw (x) : x ∈ W ↔ x ∈ V ∧ T x = z • x := and_congr_right fun _ ↦ sub_eq_zero
  have hs : SiegelBarrier.Stable Y W := by
    intro k x hx
    obtain ⟨hx,he⟩ := (hw x).mp hx
    apply (hw _).mpr
    exact ⟨hV.stable _ _ hx,by rw [h,he,map_smul]⟩
  have hne : W ≠ ⊥ := by
    have hv' := (hw v.val).mpr ⟨v.prop,congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)⟩
    intro he
    rw [he,Submodule.mem_bot] at hv'
    exact hn (Subtype.ext hv')
  exact ⟨z,fun x hx ↦ ((hw x).mp (hV.simple W inf_le_left hs hne hx)).2⟩

end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange

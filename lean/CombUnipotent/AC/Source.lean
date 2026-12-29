import CombUnipotent.AC.Module
import CombUnipotent.AC.Quotient

/-! # Constructing the source filtration of JAMS Lemma 8.4

Use the ascending chain condition on joint submodules once, to find a finite
compact-stable generating space. Successive applications of the full Lie algebra
give finite layers. The Cartan decomposition identifies the resulting recurrence
with the trace-coordinate version used for polynomial symbols.
-/

noncomputable section

namespace BMSZ.AC.HC

open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V X G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [Group G] {Q : ClassicalSpace V} {s : Cover G Q} (M : HC s X)

theorem finite_values {ι : Type*} {f : (ι → ℂ) → X} (h : Expression f) :
    ∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧ ∀ z, f z ∈ U := by
  induction h with
  | pure p x =>
    exact ⟨Submodule.span ℂ {x},inferInstance,fun z ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))⟩
  | add _ _ ha hb =>
    obtain ⟨A,_,hA⟩ := ha
    obtain ⟨B,_,hB⟩ := hb
    exact ⟨A ⊔ B,inferInstance,fun z ↦ Submodule.add_mem_sup (hA z) (hB z)⟩

theorem orbit (x : X) :
    ∃ U : Submodule ℂ X, M.Stable U ∧ FiniteDimensional ℂ U ∧ x ∈ U := by
  let U := Submodule.span ℂ (Set.range fun g ↦ M.K g x)
  refine ⟨U,?_,?_,?_⟩
  · intro g y hy
    change y ∈ Submodule.span _ _ at hy
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨h,rfl⟩ := hy
      exact Submodule.subset_span ⟨g*h,show M.K (g*h) x = M.K g (M.K h x) by rw [map_mul]; rfl⟩
    | zero => rw [map_zero]; exact U.zero_mem
    | add _ _ _ _ hu hv => rw [map_add]; exact U.add_mem hu hv
    | smul _ _ _ hu => rw [map_smul]; exact U.smul_mem _ hu
  · obtain ⟨_,_,ha,hb,he⟩ := M.reg x
    obtain ⟨A,_,hA⟩ := finite_values ha
    obtain ⟨B,_,hB⟩ := finite_values hb
    apply Submodule.finiteDimensional_of_le (S₂ := A ⊔ B)
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have h := (A ⊔ B).smul_mem (s.vacuum g⁻¹)
      (show s.vacuum g • M.K g x ∈ A ⊔ B by
        rw [he]; exact Submodule.add_mem_sup (hA _) (B.smul_mem _ (hB _)))
    rwa [← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul] at h
  · exact Submodule.subset_span ⟨1,by simp⟩

theorem Stable.sup {M : HC s X} {U T : Submodule ℂ X} (hu : M.Stable U) (ht : M.Stable T) :
    M.Stable (U ⊔ T) := by
  intro g x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (hu g y hy) (ht g z hz)

def grow (U : Submodule ℂ X) : Submodule ℂ X :=
  U ⊔ Submodule.span ℂ {y | ∃ a x, x ∈ U ∧ M.D a x = y}

theorem grow_mono : Monotone M.grow := by
  intro U T h
  refine sup_le_sup h (Submodule.span_mono ?_)
  rintro _ ⟨a,x,hx,rfl⟩
  exact ⟨a,x,h hx,rfl⟩

theorem stable_grow {U : Submodule ℂ X} (h : M.Stable U) : M.Stable (M.grow U) := by
  apply h.sup
  intro g y hy
  induction hy using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨a,x,hx,rfl⟩ := hy
    rw [M.cov]
    exact Submodule.subset_span ⟨_,_,h g _ hx,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul _ _ _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu

variable (B : Submodule ℂ X)

def stage : ℕ → Submodule ℂ X
  | 0 => ⊥
  | 1 => B
  | n+2 => M.grow (stage (n+1))

theorem stage_mono : Monotone (M.stage B) := by
  apply monotone_nat_of_le_succ
  rintro (_|n)
  · exact bot_le
  rw [stage]
  exact le_sup_left

theorem stage_step (a : Q.g) (n : ℕ) (x : X) (h : x ∈ M.stage B n) :
    M.D a x ∈ M.stage B (n+1) := by
  cases n with
  | zero =>
    rw [stage,Submodule.mem_bot] at h
    rw [h,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    rw [stage]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨a,x,h,rfl⟩)

theorem stage_stable (hB : M.Stable B) (n : ℕ) : M.Stable (M.stage B n) := by
  induction n with
  | zero =>
    intro g x hx
    rw [stage,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    cases n with
    | zero => exact hB
    | succ n => rw [stage]; exact M.stable_grow ih

def hull (hB : M.Stable B) : M.Parts :=
  ⟨⨆ n, M.stage B n,by
    have h {x : X} : x ∈ ⨆ n, M.stage B n ↔ ∃ n, x ∈ M.stage B n :=
      Submodule.mem_iSup_of_directed _ (M.stage_mono B).directed_le
    constructor
    · intro g x hx
      obtain ⟨n,hn⟩ := h.mp hx
      exact h.mpr ⟨n,M.stage_stable B hB n g x hn⟩
    intro a x hx
    obtain ⟨n,hn⟩ := h.mp hx
    exact h.mpr ⟨_,M.stage_step B a n x hn⟩⟩

theorem hull_mono {T : Submodule ℂ X} (hB : M.Stable B) (hT : M.Stable T) (h : B ≤ T) :
    M.hull B hB ≤ M.hull T hT := by
  change (⨆ n, M.stage B n) ≤ ⨆ n, M.stage T n
  apply iSup_mono
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    cases n with
    | zero => exact h
    | succ n => exact M.grow_mono ih

theorem generators (h : M.FiniteLength) :
    ∃ U : Submodule ℂ X, M.Stable U ∧ FiniteDimensional ℂ U ∧
      ∀ x, ∃ n, x ∈ M.stage U n := by
  let S : Set M.Parts := {T | ∃ U, ∃ hU : M.Stable U, FiniteDimensional ℂ U ∧ M.hull U hU = T}
  obtain ⟨B,hB,hf,_⟩ := M.orbit 0
  obtain ⟨_,⟨U,hU,hfU,rfl⟩,hmax⟩ := h.acc.has_min S ⟨M.hull B hB,B,hB,hf,rfl⟩
  refine ⟨U,hU,hfU,fun x ↦ ?_⟩
  obtain ⟨T,hT,hfT,hx⟩ := M.orbit x
  have he := (M.hull_mono U hU (hU.sup hT) le_sup_left).eq_or_lt.resolve_right
    (hmax _ ⟨_,hU.sup hT,inferInstance,rfl⟩)
  have hx' : x ∈ (M.hull U hU).val := by
    rw [he]
    exact (le_iSup (M.stage (U ⊔ T)) 1) (Submodule.mem_sup_right hx)
  exact (Submodule.mem_iSup_of_directed _ (M.stage_mono U).directed_le).mp hx'

variable [FiniteDimensional ℂ V]

theorem grow_finite [FiniteDimensional ℂ B] : FiniteDimensional ℂ (M.grow B) := by
  let f : Q.g ⊗[ℂ] B →ₗ[ℂ] X := TensorProduct.lift (M.D.compl₂ B.subtype)
  have : FiniteDimensional ℂ f.range := Module.Finite.of_fg (Submodule.fg_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := B ⊔ f.range)
  refine sup_le_sup_left ?_ _
  apply Submodule.span_le.mpr
  rintro _ ⟨a,x,hx,rfl⟩
  exact ⟨a ⊗ₜ[ℂ] (⟨x,hx⟩ : B),rfl⟩

theorem stage_finite [FiniteDimensional ℂ B] (n : ℕ) : FiniteDimensional ℂ (M.stage B n) := by
  induction n with
  | zero => rw [stage]; infer_instance
  | succ n ih =>
    cases n with
    | zero => assumption
    | succ n => exact M.grow_finite _

def layers : Layers V X where
  space := M.stage B
  start := rfl
  mono := M.stage_mono B
  act u := M.D (direction Q u)
  step u := M.stage_step B _
  bracket u v n x hx := by
    have h := M.stage_step B (bracket (direction Q u) (direction Q v)) n x hx
    rw [M.lie] at h
    exact h

theorem stage_good (hB : M.Stable B) [FiniteDimensional ℂ B]
    (he : ∀ x, ∃ n, x ∈ M.stage B n) : Good (M.layers B) M.K := by
  refine ⟨M.stage_finite B,he,fun g n ↦ M.stage_stable B hB n g,1,?_⟩
  rintro (_|n) hn
  · omega
  refine le_antisymm ?_ ((M.layers B).nextSpace_le _)
  change M.grow (M.stage B (n+1)) ≤ _
  refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
  rintro _ ⟨a,x,hx,rfl⟩
  let c : Q.k := ⟨_,Q.compactPart_mem a.prop⟩
  let p : Q.p := ⟨_,Q.noncompactPart_mem a.prop⟩
  obtain ⟨u,hu⟩ := direction_onto Q p
  have ha : (⟨c.val,(Q.mem_k.mp c.prop).1⟩ : Q.g) + direction Q u = a := by
    rw [hu]
    exact Subtype.ext (Q.cartan_sum _)
  rw [← ha,map_add,LinearMap.add_apply]
  exact Submodule.add_mem_sup (M.compact_stable (M.stage_stable B hB (n+1)) c hx)
    (Submodule.subset_span ⟨u,x,hx,rfl⟩)

/-- Every finite length source has a good filtration for its given actions. -/
theorem exists_good (h : M.FiniteLength) :
    ∃ F : Layers V X, Good F M.K ∧ ∀ u, F.act u = M.D (direction Q u) := by
  obtain ⟨U,hU,_,he⟩ := M.generators h
  exact ⟨M.layers U,M.stage_good U hU he,fun _ ↦ rfl⟩

end BMSZ.AC.HC

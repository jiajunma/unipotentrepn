import CombUnipotent.Analysis.IntegralThetaAlgebraic

/-! # Fixed vectors and coinvariants in a locally finite semisimple module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module

variable {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  (ρ : G →* Module.End ℂ E)

def Invariant (T : Submodule ℂ E) := ∀ g x, x ∈ T → ρ g x ∈ T

def fixed : Submodule ℂ E where
  carrier := {x | ∀ g, ρ g x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add,hx g,hy g]
  smul_mem' c _ hx g := by rw [map_smul,hx g]

def differencesIn (T : Submodule ℂ E) :=
  Submodule.span ℂ {z | ∃ (g : G) (y : E), y ∈ T ∧ ρ g y - y = z}

abbrev moving := differencesIn ρ ⊤

theorem diff_mem (g : G) {T : Submodule ℂ E} {y : E} (hy : y ∈ T) :
    ρ g y - y ∈ differencesIn ρ T :=
  Submodule.subset_span ⟨g,y,hy,rfl⟩

theorem diff_mono {U T : Submodule ℂ E} (h : U ≤ T) :
    differencesIn ρ U ≤ differencesIn ρ T := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,y,hy,rfl⟩
  exact diff_mem ρ g (h hy)

theorem diff_le {T : Submodule ℂ E} (ht : Invariant ρ T) : differencesIn ρ T ≤ T := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,y,hy,rfl⟩
  exact T.sub_mem (ht g y hy) hy

theorem diff_stable (T : Submodule ℂ E) : Invariant ρ (differencesIn ρ T) := by
  intro h
  suffices he : differencesIn ρ T ≤ (differencesIn ρ T).comap (ρ h) from fun _ hx ↦ he hx
  apply Submodule.span_le.mpr
  rintro _ ⟨g,y,hy,rfl⟩
  change ρ h (ρ g y - y) ∈ differencesIn ρ T
  rw [map_sub,← mul_apply_eq_comp,← map_mul]
  simpa using Submodule.sub_mem _ (diff_mem ρ (h*g) hy) (diff_mem ρ h hy)

/-- Exactly the external reductivity properties used here. -/
structure Reductive (ρ : G →* Module.End ℂ E) : Prop where
  finite : ∀ x : E, ∃ T : Submodule ℂ E, T.FG ∧ Invariant ρ T ∧ x ∈ T
  split : ∀ T U : Submodule ℂ E, T.FG → Invariant ρ T → U ≤ T → Invariant ρ U →
    ∃ R : Submodule ℂ E, Invariant ρ R ∧ U ⊓ R = ⊥ ∧ U ⊔ R = T

variable {ρ}

namespace Reductive

theorem finite_diff (h : Reductive ρ) {x : E} (hx : x ∈ moving ρ) :
    ∃ T : Submodule ℂ E, T.FG ∧ Invariant ρ T ∧ x ∈ differencesIn ρ T := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,y,_,rfl⟩ := hx
    obtain ⟨T,hf,ht,hy⟩ := h.finite y
    exact ⟨T,hf,ht,diff_mem ρ g hy⟩
  | zero =>
    obtain ⟨T,hf,ht,_⟩ := h.finite 0
    exact ⟨T,hf,ht,Submodule.zero_mem _⟩
  | smul c x _ hx =>
    obtain ⟨T,hf,ht,hy⟩ := hx
    exact ⟨T,hf,ht,Submodule.smul_mem _ c hy⟩
  | add x y _ _ hx hy =>
    obtain ⟨T,hf,ht,hx⟩ := hx
    obtain ⟨S,hg,hs,hy⟩ := hy
    refine ⟨T ⊔ S,hf.sup hg,?_,Submodule.add_mem _ (diff_mono _ le_sup_left hx)
      (diff_mono _ le_sup_right hy)⟩
    intro g z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (ht _ _ hu))
      (Submodule.mem_sup_right (hs _ _ hv))

theorem separate (h : Reductive ρ) {x : E} (hx : x ∈ moving ρ) (hy : x ∈ fixed ρ) :
    x = 0 := by
  obtain ⟨T,hf,ht,hx⟩ := h.finite_diff hx
  have hu : Invariant ρ (fixed ρ ⊓ T) := by
    intro g y h
    rw [show ρ g y = y from h.1 g]
    exact h
  obtain ⟨R,hr,he,hs⟩ := h.split T _ hf ht inf_le_right hu
  have hm : differencesIn ρ T ≤ R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,y,hy,rfl⟩
    obtain ⟨u,hv,v,hw,rfl⟩ := Submodule.mem_sup.mp (hs.ge hy)
    rw [map_add,show ρ g u = u from hv.1 g,add_sub_add_left_eq_sub]
    exact R.sub_mem (hr _ _ hw) hw
  exact he.le ⟨⟨hy,diff_le _ ht hx⟩,hm hx⟩

theorem decompose (h : Reductive ρ) (x : E) :
    ∃ y ∈ fixed ρ, x - y ∈ moving ρ := by
  obtain ⟨T,hf,ht,hx⟩ := h.finite x
  obtain ⟨R,hr,he,hs⟩ := h.split T _ hf ht (diff_le ρ ht) (diff_stable ρ T)
  obtain ⟨u,hu,y,hy,rfl⟩ := Submodule.mem_sup.mp (hs.ge hx)
  refine ⟨y,?_,by rw [add_sub_cancel_right]; exact diff_mono _ le_top hu⟩
  have hyt : y ∈ T := hs.le (Submodule.mem_sup_right hy)
  intro g
  exact sub_eq_zero.mp (he.le ⟨diff_mem _ g hyt,R.sub_mem (hr _ _ hy) hy⟩)

def equivalence (h : Reductive ρ) : fixed ρ ≃ₗ[ℂ] E ⧸ moving ρ :=
  LinearEquiv.ofBijective ((moving ρ).mkQ.comp (fixed ρ).subtype) (by
    constructor
    · intro x y he
      exact Subtype.ext <| sub_eq_zero.mp
        (h.separate ((Submodule.Quotient.eq _).mp he) ((fixed ρ).sub_mem x.prop y.prop))
    · intro z
      obtain ⟨x,rfl⟩ := (moving ρ).mkQ_surjective z
      obtain ⟨y,hy,hz⟩ := h.decompose x
      exact ⟨⟨y,hy⟩,((Submodule.Quotient.eq _).mpr hz).symm⟩)

theorem equivalence_apply (h : Reductive ρ) (x : fixed ρ) :
    h.equivalence x = (moving ρ).mkQ x.val := rfl

end Reductive

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre

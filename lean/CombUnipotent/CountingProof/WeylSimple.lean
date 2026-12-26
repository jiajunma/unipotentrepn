import CombUnipotent.CountingProof.WeylFibre
import CombUnipotent.CountingProof.WeylSupport

/-! # Irreducibility of the signed bipartition model -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type*} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Perm I) V}
  {σ : Representation ℂ (Perm I) W}
open LinearMap Representation

def value (ρ : Representation ℂ (Perm I) V) (σ : Representation ℂ (Perm I) W) :
    model ρ σ →ₗ[ℂ] (V →ₗ[ℂ] W) where
  toFun F := F.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I] {U : Submodule ℂ (model ρ σ)}
  (hu : ∀ g, ∀ F ∈ U, action ρ σ g F ∈ U)
include hu

theorem transport {F} (h : F ∈ U) (s t : Perm (Doubled I)) :
    ∃ G ∈ U, G.val t = F.val s := by
  refine ⟨_,hu (permute (t*s⁻¹)) F h,?_⟩
  rw [action_eval]
  simp [phase]

theorem patch (hs : U.map (value ρ σ) = ⊤) (F : model ρ σ)
    (l : Finset (Perm (Doubled I))) :
    ∃ G ∈ U, ∀ t ∈ l, G.val t = F.val t := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨0,U.zero_mem,by simp⟩
  | @insert s l _ ih =>
    obtain ⟨G,hg,he⟩ := ih
    obtain ⟨K,hk,hv⟩ : (F-G).val s ∈ U.map (value ρ σ) := by rw [hs]; trivial
    obtain ⟨L,hl,ht⟩ := transport hu hk 1 s
    obtain ⟨D,hd,ha,hb⟩ := project hu hl s
    have hv' : (D+G).val s = F.val s := by
      change D.val s + G.val s = _
      rw [ha,ht,show K.val 1 = F.val s - G.val s from hv,sub_add_cancel]
    refine ⟨_,U.add_mem hd hg,fun t h ↦ ?_⟩
    rcases Finset.mem_insert.mp h with rfl|hh
    · exact hv'
    by_cases hst : side s = side t
    · exact same_value hst hv'
    change D.val t + G.val t = _
    rw [hb t hst,zero_add,he t hh]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [ρ.IsIrreducible] [σ.IsIrreducible]

theorem value_whole (hne : U ≠ ⊥) : U.map (value ρ σ) = ⊤ := by
  obtain ⟨F,hf,hF⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨s,hs⟩ : ∃ s, F.val s ≠ 0 := by
    by_contra! h
    exact hF (Subtype.ext (funext h))
  obtain ⟨G,hg,he⟩ := transport hu hf s 1
  refine matrix_whole ρ σ _ ?_ (Submodule.mem_map_of_mem (f := value ρ σ) hg)
    (show G.val 1 ≠ 0 by rwa [he])
  rintro _ ⟨K,hk,rfl⟩ p q
  obtain ⟨D,hd,ht⟩ := transport hu hk (both p q) 1
  refine ⟨D,hd,?_⟩
  change D.val 1 = σ q⁻¹ ∘ₗ K.val 1 ∘ₗ ρ p
  rw [ht,← one_mul (both p q),frame_eq]

theorem whole (hne : U ≠ ⊥) : U = ⊤ := by
  classical
  refine eq_top_iff.mpr fun F _ ↦ ?_
  obtain ⟨G,hg,he⟩ := patch hu (value_whole hu hne) F Finset.univ
  exact (show G = F from Subtype.ext (funext fun s ↦ he s (Finset.mem_univ _))) ▸ hg

omit hu in
theorem action_irreducible (hn : Nontrivial (model ρ σ)) :
    (action ρ σ).IsIrreducible := by
  have h : Nontrivial (Subrepresentation (action ρ σ)) :=
    ⟨⊥,⊤,fun h ↦ bot_ne_top (α := Submodule ℂ (model ρ σ))
      (congrArg Subrepresentation.toSubmodule h)⟩
  constructor
  intro T
  by_cases he : T.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.ext he)
  exact Or.inr (Subrepresentation.ext (whole
    (U := T.toSubmodule) (fun g _ hx ↦ T.apply_mem_toSubmodule g hx) he))

end BMSZ.Counting.Paired

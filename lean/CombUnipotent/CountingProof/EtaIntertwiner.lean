import CombUnipotent.CountingProof.WeylModel

/-! # Evaluation of the eta-space at the standard frame -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type*} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Perm I) V}
  {σ : Representation ℂ (Perm I) W}
open LinearMap Representation

variable [Fintype I] {F : model ρ σ} {s : Perm (Doubled I)} {p q : Perm I}

theorem eta_zero (h : F ∈ etaSpace ρ σ) (hs : ¬ Transversal s) : F.val s = 0 := by
  by_contra hne
  apply hs
  rw [transversal_iff]
  intro g hg
  have hh := eta_iff.mp h g s
  rw [hg,one_mul] at hh
  exact smul_left_injective ℂ hne hh

theorem eta_perm (h : F ∈ etaSpace ρ σ) {t : Perm (Doubled I)} (ht : permute t ∈ H I)
    (s : Perm (Doubled I)) : F.val (t*s) = F.val s := by
  simpa [phase,eta_apply] using (eta_iff.mp h ⟨_,ht⟩ s).symm

theorem eta_runs (h : F ∈ etaSpace ρ σ) (hs : Runs s p q) :
    F.val s = σ q⁻¹ ∘ₗ F.val 1 ∘ₗ ρ p := by
  obtain ⟨t,ht,rfl⟩ := hs.factor
  rw [eta_perm h ht,← one_mul (both p q),frame_eq]

theorem eta_commutes (h : F ∈ etaSpace ρ σ) (p : Perm I) :
    F.val 1 ∘ₗ ρ p = σ p ∘ₗ F.val 1 := by
  have ha := F.prop 1 p p
  have hb := eta_perm h (both_mem p) 1
  rw [mul_one] at hb
  rw [one_mul,hb] at ha
  exact ha.symm

/-- Evaluation embeds into the Schur intertwiner space. -/
def evaluate (ρ : Representation ℂ (Perm I) V) (σ : Representation ℂ (Perm I) W) :
    etaSpace ρ σ →ₗ[ℂ] IntertwiningMap ρ σ where
  toFun F := ⟨F.val.val 1,eta_commutes F.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_inj : Function.Injective (evaluate ρ σ) := by
  intro F G h
  have he : F.val.val 1 = G.val.val 1 := congrArg IntertwiningMap.toLinearMap h
  apply Subtype.ext
  apply Subtype.ext
  funext s
  by_cases hs : Transversal s
  · obtain ⟨p,q,hs⟩ := hs
    rw [eta_runs F.prop hs,eta_runs G.prop hs,he]
  rw [eta_zero F.prop hs,eta_zero G.prop hs]

open scoped Classical in
/-- Extend by zero away from the single transverse double coset. -/
def fromHom (L : IntertwiningMap ρ σ) : Frames I V W := fun s ↦
  if h : Transversal s then σ (h.choose_spec.choose)⁻¹ ∘ₗ L.toLinearMap ∘ₗ ρ h.choose else 0

omit [Fintype I] in
theorem fromHom_zero (L : IntertwiningMap ρ σ) (hs : ¬ Transversal s) :
    fromHom L s = 0 := by simp [fromHom,hs]

omit [Fintype I] in
theorem fromHom_runs (L : IntertwiningMap ρ σ) (hs : Runs s p q) :
    fromHom L s = σ q⁻¹ ∘ₗ L.toLinearMap ∘ₗ ρ p := by
  have h : Transversal s := ⟨p,q,hs⟩
  obtain ⟨hp,hq⟩ := hs.unique h.choose_spec.choose_spec
  rw [fromHom,dite_eq_left h,hp,hq]

omit [Fintype I] in
theorem fromHom_model (L : IntertwiningMap ρ σ) : fromHom L ∈ model ρ σ := by
  intro s u v
  by_cases hs : Transversal s
  · obtain ⟨p,q,h⟩ := hs
    rw [fromHom_runs L (h.right u v),fromHom_runs L h]
    apply LinearMap.ext
    intro x
    simp only [comp_apply,mul_inv_rev,map_mul,mul_apply_eq_comp,rep_cancel]
  rw [fromHom_zero L (mt (trans_right u v).mp hs),fromHom_zero L hs,comp_zero,zero_comp]

omit [Fintype I] in
theorem fromHom_left (L : IntertwiningMap ρ σ) (g : H I) (hs : Runs s p q) :
    fromHom L (g.val.π*s) = fromHom L s := by
  obtain ⟨w,hw⟩ := (mem_H.mp g.prop).1
  rw [fromHom_runs L (hs.left hw),fromHom_runs L hs]
  apply LinearMap.ext
  intro x
  simp only [comp_apply,mul_inv_rev,map_mul,mul_apply_eq_comp]
  change σ q⁻¹ (σ w⁻¹ (L (ρ w (ρ p x)))) = σ q⁻¹ (L (ρ p x))
  rw [L.isIntertwining,rep_cancel']

theorem fromHom_eta (L : IntertwiningMap ρ σ) :
    (⟨fromHom L,fromHom_model L⟩ : model ρ σ) ∈ etaSpace ρ σ := by
  rw [eta_iff]
  intro g s
  change phase g.val s • fromHom L s = eta g • fromHom L (g.val.π * s)
  by_cases hs : Transversal s
  · obtain ⟨p,q,h⟩ := hs
    rw [h.phase_eq,fromHom_left L g h]
  rw [fromHom_zero L hs,fromHom_zero L (mt (trans_left g).mp hs),smul_zero,smul_zero]

theorem evaluate_surj : Function.Surjective (evaluate ρ σ) := by
  intro L
  refine ⟨⟨_,fromHom_eta L⟩,IntertwiningMap.ext ?_⟩
  change fromHom L 1 = L.toLinearMap
  rw [fromHom_runs L Runs.one,inv_one,map_one,map_one]
  rfl

def etaEquiv (ρ : Representation ℂ (Perm I) V) (σ : Representation ℂ (Perm I) W) :
    etaSpace ρ σ ≃ₗ[ℂ] IntertwiningMap ρ σ :=
  LinearEquiv.ofBijective (evaluate ρ σ) ⟨evaluate_inj,evaluate_surj⟩

theorem eta_one [FiniteDimensional ℂ V] [ρ.IsIrreducible] :
    Module.finrank ℂ (etaSpace ρ ρ) = 1 :=
  (etaEquiv ρ ρ).finrank_eq.trans (IsIrreducible.finrank_intertwiningMap_self ρ)

theorem eta_none [ρ.IsIrreducible] [σ.IsIrreducible] [IsEmpty (Representation.Equiv ρ σ)] :
    etaSpace ρ σ = ⊥ := by
  apply eq_bot_iff.mpr
  intro F hF
  exact congrArg Subtype.val (evaluate_inj (show evaluate ρ σ ⟨F,hF⟩ = evaluate ρ σ 0 from
    Subsingleton.elim _ _))

end BMSZ.Counting.Paired

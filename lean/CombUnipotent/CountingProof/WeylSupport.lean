import CombUnipotent.CountingProof.WeylModel

/-! # Separating the two-colour classes of frames by sign changes -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type*} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Perm I) V}
  {σ : Representation ℂ (Perm I) W}
open LinearMap Representation

def side (s : Perm (Doubled I)) (x : Doubled I) := (s⁻¹ x).2

variable [Fintype I] {s t : Perm (Doubled I)}

theorem same_side (h : side s = side t) : ∃ p q, t = s * both p q := by
  let u := s⁻¹*t
  have hu (x) : (u x).2 = x.2 := by
    change side s (t x) = x.2
    rw [h]; simp [side]
  have hb (b) : Function.Bijective (fun i ↦ (u (i,b)).1) := by
    apply Finite.injective_iff_bijective.mp
    intro i j he
    have hx := u.injective (Prod.ext he ((hu (i,b)).trans (hu (j,b)).symm))
    exact (Prod.mk.inj hx).1
  refine ⟨Equiv.ofBijective _ (hb false),Equiv.ofBijective _ (hb true),?_⟩
  apply eq_mul_of_inv_mul_eq
  apply Equiv.ext
  rintro ⟨i,b⟩
  exact Prod.ext (by cases b <;> rfl) (hu _)

theorem same_value {F G : model ρ σ} (h : side s = side t) (he : F.val s = G.val s) :
    F.val t = G.val t := by
  obtain ⟨p,q,rfl⟩ := same_side h
  rw [frame_eq,frame_eq,he]

theorem phase_flip [DecidableEq I] (x : Doubled I) (s : Perm (Doubled I)) :
    phase (flip x) s = if side s x then 1 else -1 := by
  obtain ⟨⟨i,_|_⟩,rfl⟩ := s.surjective x <;> simp [phase,SignedPerm.flip,side]

theorem action_flip [DecidableEq I] (x : Doubled I) (F : model ρ σ) (s : Perm (Doubled I)) :
    (action ρ σ (flip x) F).val s = (if side s x then (1:ℂ) else -1) • F.val s := by
  rw [action_eval,show (flip x).π = 1 from rfl,inv_one,one_mul,phase_flip]

def isolate [DecidableEq I] (s : Perm (Doubled I)) (x : Doubled I) (F : model ρ σ) : model ρ σ :=
  (2 : ℂ)⁻¹ • (F + (if side s x then (1:ℂ) else -1) • action ρ σ (flip x) F)

theorem isolate_at [DecidableEq I] (s t : Perm (Doubled I)) (x : Doubled I) (F : model ρ σ) :
    (isolate s x F).val t = if side s x = side t x then F.val t else 0 := by
  change (2 : ℂ)⁻¹ • (F.val t + (if side s x then (1:ℂ) else -1) •
    (action ρ σ (flip x) F).val t) = _
  rw [action_flip]
  cases side s x <;> cases side t x <;> simp [← two_smul ℂ,inv_smul_smul₀]

variable {U : Submodule ℂ (model ρ σ)}
  (hu : ∀ g, ∀ F ∈ U, action ρ σ g F ∈ U)

include hu

theorem project_finite {F} (h : F ∈ U) (s : Perm (Doubled I)) (l : Finset (Doubled I)) :
    ∃ G ∈ U, G.val s = F.val s ∧
      ∀ t, (∃ x ∈ l, side s x ≠ side t x) → G.val t = 0 := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨F,h,rfl,by simp⟩
  | @insert x l _ ih =>
    obtain ⟨G,hg,hs,he⟩ := ih
    refine ⟨isolate s x G,U.smul_mem _ (U.add_mem hg (U.smul_mem _ (hu _ G hg))),
      by rw [isolate_at,ite_eq_left rfl,hs],?_⟩
    rintro t ⟨y,hy,hn⟩
    rw [isolate_at]
    rcases Finset.mem_insert.mp hy with rfl|hl
    · exact ite_eq_right hn
    simp [he t ⟨y,hl,hn⟩]

theorem project {F} (h : F ∈ U) (s : Perm (Doubled I)) :
    ∃ G ∈ U, G.val s = F.val s ∧ ∀ t, side s ≠ side t → G.val t = 0 := by
  obtain ⟨G,hg,hs,he⟩ := project_finite hu h s Finset.univ
  refine ⟨G,hg,hs,fun t ht ↦ he t ?_⟩
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  exact ⟨x,Finset.mem_univ _,hx⟩

end BMSZ.Counting.Paired

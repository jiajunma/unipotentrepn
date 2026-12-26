import CombUnipotent.Specht.FourierSupport

/-! # Splittings of the letters and their signed stabilizers -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Roots Sum
variable {I J K : Type}

def rename (e : I ≃ K) : SignedPerm I →* SignedPerm K where
  toFun g := ⟨e.permCongr g.π, g.ε ∘ e.symm,fun _ ↦ g.sq _⟩
  map_one' := SignedPerm.ext (map_one e.permCongrHom) rfl
  map_mul' g h := by
    refine SignedPerm.ext (e.permCongr_mul _ _) (funext fun k ↦ ?_)
    change g.ε (h.π (e.symm k)) * _ = g.ε (e.symm (e.permCongr h.π k)) * _
    simp

@[simp] theorem rename_perm (e : I ≃ K) (g : SignedPerm I) (i : I) :
    (rename e g).π (e i) = e (g.π i) := by
  change e.permCongr _ _ = _
  simp

@[simp] theorem rename_sign (e : I ≃ K) (g : SignedPerm I) (i : I) :
    (rename e g).ε (e i) = g.ε i := by
  change g.ε (e.symm _) = _
  simp

theorem rename_symm (e : I ≃ K) (g : SignedPerm I) : rename e.symm (rename e g) = g := by
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change e.symm ((rename e g).π (e i)) = g.π i
    simp
  · exact rename_sign e g i

def signedCongr (e : I ≃ K) : SignedPerm I ≃* SignedPerm K :=
  { rename e with
    invFun := rename e.symm
    left_inv := rename_symm e
    right_inv := rename_symm e.symm }

variable (e : I ⊕ J ≃ K)

/-- The right block records the negative sign character. -/
def coloring (k : K) : Bool := (e.symm k).isRight

@[simp] theorem coloring_apply (x : I ⊕ J) : coloring e (e x) = x.isRight := by
  simp [coloring]

def leftSet : I ≃ {x // ¬coloring e x} :=
  Equiv.ofBijective (fun i ↦ ⟨e (inl i),by simp⟩) (by
    refine ⟨fun _ _ he ↦ inl.inj (e.injective (congrArg Subtype.val he)),?_⟩
    rintro ⟨k,hk⟩
    obtain ⟨i|j,rfl⟩ := e.surjective k
    · exact ⟨i,rfl⟩
    · simp at hk)

def rightSet : J ≃ {x // coloring e x} :=
  Equiv.ofBijective (fun j ↦ ⟨e (inr j),by simp⟩) (by
    refine ⟨fun _ _ he ↦ inr.inj (e.injective (congrArg Subtype.val he)),?_⟩
    rintro ⟨k,hk⟩
    obtain ⟨i|j,rfl⟩ := e.surjective k
    · simp at hk
    · exact ⟨j,rfl⟩)

def block : SignedPerm I × SignedPerm J →* SignedPerm K := (rename e).comp blocks

theorem block_inj : Function.Injective (block e) :=
  (signedCongr e).injective.comp blocks_injective

@[simp] theorem block_left (x : SignedPerm I × SignedPerm J) (i : I) :
    (block e x).π (e (inl i)) = e (inl (x.1.π i)) :=
  rename_perm e (blocks x) _

@[simp] theorem block_right (x : SignedPerm I × SignedPerm J) (j : J) :
    (block e x).π (e (inr j)) = e (inr (x.2.π j)) :=
  rename_perm e (blocks x) _

@[simp] theorem block_sign_left (x : SignedPerm I × SignedPerm J) (i : I) :
    (block e x).ε (e (inl i)) = x.1.ε i := rename_sign e (blocks x) _

@[simp] theorem block_sign_right (x : SignedPerm I × SignedPerm J) (j : J) :
    (block e x).ε (e (inr j)) = x.2.ε j := rename_sign e (blocks x) _

theorem block_fixes (x) : Fixes (coloring e) (block e x).π := by
  intro k
  obtain ⟨i|j,rfl⟩ := e.surjective k <;> simp

def restrictSigns {p : K → Prop} (a : I ≃ {x // p x}) (g : SignedPerm K)
    (hp : ∀ k, p (g.π k) ↔ p k) : SignedPerm I :=
  ⟨a.symm.permCongr (g.π.subtypePerm hp),fun i ↦ g.ε (a i),fun _ ↦ g.sq _⟩

theorem restrict_perm {p : K → Prop} (a : I ≃ {x // p x}) (g : SignedPerm K)
    (hp : ∀ k, p (g.π k) ↔ p k) (i : I) :
    (a ((restrictSigns a g hp).π i)).val = g.π (a i).val := by
  change (a (a.symm ((g.π.subtypePerm hp) (a i)))).val = _
  rw [apply_symm_apply]
  rfl

theorem block_range (g : SignedPerm K) :
    (∃ x, block e x = g) ↔ Fixes (coloring e) g.π := by
  refine ⟨by rintro ⟨x,rfl⟩; exact block_fixes _ _,fun h ↦ ?_⟩
  have l : ∀ i, ¬coloring e (g.π i) ↔ ¬coloring e i := fun i ↦ by rw [h i]
  have r : ∀ i, coloring e (g.π i) ↔ coloring e i := fun i ↦ by rw [h i]
  refine ⟨(restrictSigns (leftSet e) g l,restrictSigns (rightSet e) g r),
    SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_)⟩
  · obtain ⟨i|j,rfl⟩ := e.surjective k
    · rw [block_left]
      exact restrict_perm (leftSet e) g l i
    · rw [block_right]
      exact restrict_perm (rightSet e) g r j
  · obtain ⟨i|j,rfl⟩ := e.surjective k
    · rw [block_sign_left]; rfl
    · rw [block_sign_right]; rfl

theorem phase_block [Fintype I] [Fintype J] [Fintype K] (x : SignedPerm I × SignedPerm J) :
    phase (coloring e) (block e x) = parity x.2 := by
  unfold phase
  rw [← Equiv.prod_comp e,Fintype.prod_sum_type]
  simp [parity_apply]

end BMSZ.Counting.Wreath

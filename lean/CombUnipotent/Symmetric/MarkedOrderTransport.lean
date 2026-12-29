import CombUnipotent.Symmetric.MarkedOrderedCartan
import CombUnipotent.Symmetric.MarkedTransport

/-! # Transport of the Borel, abstract Cartan and dual numbering in Counting (4.1) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {B C : Basis (Fin n) ℂ V} {σ : S n} {g : V ≃ₗ[ℂ] V}

theorem coord_carries (hg : Frame.Carries B C σ g) (i : Fin n) {t : ℂˣ}
    (ht : g (B i) = (t : ℂ) • C (σ i)) (v : V) :
    C.repr (g v) (σ i) = (t : ℂ) * B.repr v i := by
  have e : (C.coord (σ i)).comp g.toLinearMap = (t : ℂ) • B.coord i := by
    apply B.ext
    intro j
    change C.repr (g (B j)) (σ i) = (t : ℂ) * B.repr (B j) i
    by_cases he : j = i
    · subst j
      simp [ht]
    · obtain ⟨s, hs⟩ := hg j
      simp [hs, he, Ne.symm he]
  exact DFunLike.congr_fun e v

theorem entry_carries (hg : Frame.Carries B C σ g) (f : End ℂ V) (i j : Fin n)
    {s t : ℂˣ} (hs : g (B i) = (s : ℂ) • C (σ i)) (ht : g (B j) = (t : ℂ) • C (σ j)) :
    (t : ℂ) * entry C (g.conj f) (σ i) (σ j) = (s : ℂ) * entry B f i j := by
  have he : g.conj f (g (B j)) = g (f (B j)) := by
    rw [LinearEquiv.conj_apply_apply, g.symm_apply_apply]
  rw [ht, map_smul] at he
  rw [entry, entry, ← coord_carries hg i hs, ← he, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem entry_carries_zero (hg : Frame.Carries B C σ g) (f : End ℂ V) (i j : Fin n) :
    entry C (g.conj f) (σ i) (σ j) = 0 ↔ entry B f i j = 0 := by
  obtain ⟨s, hs⟩ := hg i
  obtain ⟨t, ht⟩ := hg j
  simpa only [mul_eq_zero, t.ne_zero, s.ne_zero, false_or] using
    (congrArg (fun x ↦ x = 0) (entry_carries hg f i j hs ht)).to_iff

theorem diagonal_carries (hg : Frame.Carries B C σ g) (f : End ℂ V) (i : Fin n) :
    entry C (g.conj f) (σ i) (σ i) = entry B f i i := by
  obtain ⟨s, hs⟩ := hg i
  exact mul_left_cancel₀ s.ne_zero (entry_carries hg f i i hs hs)

variable (a b : S n)

theorem triangular_carries (hg : Frame.Carries B C σ g) (f : End ℂ V) :
    g.conj f ∈ triangular C b ↔ f ∈ triangular B (b * σ) := by
  rw [mem_triangular, mem_triangular]
  constructor
  · intro h i j hij
    exact (entry_carries_zero hg f i j).mp (h _ _ hij)
  · intro h i j hij
    obtain ⟨k, rfl⟩ := σ.surjective i
    obtain ⟨l, rfl⟩ := σ.surjective j
    exact (entry_carries_zero hg f k l).mpr (h _ _ hij)

theorem carries_borel_iff (hg : Frame.Carries B C σ g) :
    (∀ f : End ℂ V, f ∈ triangular B a → g.conj f ∈ triangular C b) ↔ b * σ = a := by
  constructor
  · intro h
    exact (triangular_inclusion B a (b := b * σ) fun f hf ↦
      (triangular_carries b hg f).mp (h f hf)).symm
  · intro e f hf
    rwa [triangular_carries b hg, e]

/-- Line transport on the diagonal algebra. It is independent of the choice of scales. -/
def lineEquiv (B C : Basis (Fin n) ℂ V) (σ : S n) : diagonalLie B ≃ₗ[ℂ] diagonalLie C :=
  (xi B σ).symm.trans (diagonalEquiv C).symm

theorem lineEquiv_apply (B C : Basis (Fin n) ℂ V) (σ : S n) (d : diagonalLie B) (i : Fin n) :
    (lineEquiv B C σ d).val (C (σ i)) = entry B d.val i i • C (σ i) := by
  rw [lineEquiv, LinearEquiv.trans_apply, diagonalEquiv_symm_apply]
  change diagonalEquiv B d (σ.symm (σ i)) • _ = _
  rw [σ.symm_apply_apply, diagonalEquiv_apply]

theorem lineEquiv_conj (hg : Frame.Carries B C σ g) (d : diagonalLie B) :
    (lineEquiv B C σ d).val = g.conj d.val := by
  have e : (lineEquiv B C σ d).val.comp g.toLinearMap = g.toLinearMap.comp d.val := by
    apply B.ext
    intro i
    obtain ⟨t, ht⟩ := hg i
    change (lineEquiv B C σ d).val (g (B i)) = g (d.val (B i))
    rw [diagonal_apply B d, readDiagonal_apply, ht, map_smul, map_smul, ht,
      lineEquiv_apply, smul_comm]
  apply LinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := g.surjective v
  rw [LinearEquiv.conj_apply_apply, g.symm_apply_apply]
  exact DFunLike.congr_fun e v

theorem lineEquiv_xi (B C : Basis (Fin n) ℂ V) (σ : S n) (z : Fin n → ℂ) :
    lineEquiv B C σ (xi B a z) = xi C (a * σ⁻¹) z := by
  apply Subtype.ext
  apply C.ext
  intro j
  obtain ⟨i, rfl⟩ := σ.surjective j
  rw [lineEquiv_apply, xi_apply, ← readDiagonal_apply, read_eigenvalue B (xi_apply B a z i)]
  change _ = z (a (σ.symm (σ i))) • C (σ i)
  rw [σ.symm_apply_apply]

theorem carries_xi_iff (hg : Frame.Carries B C σ g) :
    (∀ z, g.conj (xi B a z).val = (xi C b z).val) ↔ b * σ = a := by
  rw [← eq_mul_inv_iff_mul_eq]
  constructor
  · intro h
    apply xi_injective C
    apply LinearEquiv.ext
    intro z
    rw [← lineEquiv_xi a B C σ z]
    exact Subtype.ext ((h z).symm.trans (lineEquiv_conj hg _).symm)
  · rintro rfl z
    rw [← lineEquiv_conj hg, lineEquiv_xi]

theorem lineEquiv_xiDual (B C : Basis (Fin n) ℂ V) (σ : S n) (w : Dual ℂ (Fin n → ℂ))
    (d : diagonalLie B) : xiDual C (a * σ⁻¹) w (lineEquiv B C σ d) = xiDual B a w d := by
  obtain ⟨z, rfl⟩ := (xi B a).surjective d
  rw [lineEquiv_xi, xiDual_apply, xiDual_apply]

theorem carries_xiDual_iff (B C : Basis (Fin n) ℂ V) (σ : S n) :
    (∀ w d, xiDual C b w (lineEquiv B C σ d) = xiDual B a w d) ↔ b * σ = a := by
  rw [← eq_mul_inv_iff_mul_eq]
  constructor
  · intro h
    apply xiDual_injective C
    apply LinearEquiv.ext
    intro w
    apply LinearMap.ext
    intro d
    obtain ⟨d, rfl⟩ := (lineEquiv B C σ).surjective d
    rw [h, lineEquiv_xiDual]
  · rintro rfl
    exact lineEquiv_xiDual a B C σ

end BMSZ.Counting.Symmetric.Marked.Cartan

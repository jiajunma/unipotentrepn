import CombUnipotent.CountingProof.SplitStandard

/-! # Maps between oriented quaternionic standard spaces

The order and the factor i in Counting (6.5) force the same action of J
on any two lists. The change of basis has positive determinant. After
normalization by the reversed pairing it therefore has determinant one.
The argument applies also to odd quaternionic rank and to rank zero.
-/

noncomputable section

namespace BMSZ.Counting.Standard.PairedList
open BMSZ.Orbit Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {J : V →ₗ⋆[ℂ] V} {K : W →ₗ⋆[ℂ] W} {m : ℕ} {b c : Basis (Fin m) ℂ V}

theorem map {v : Fin m → V} (h : PairedList J v)
    {e : V ≃ₗ[ℂ] W} (he : ∀ x, K (e x) = e (J x)) : PairedList K (e ∘ v) := by
  refine ⟨h.1, fun i hi ↦ ?_⟩
  obtain ⟨x, ha, hb⟩ := h.2 i hi
  exact ⟨e x, by simp [ha], by simp [hb, he]⟩

theorem actions (hj : JSquare true J) (h : PairedList J b) (i : ℕ) (hi : 2 * i + 1 < m) :
    J (b ⟨2 * i, by omega⟩) = -Complex.I • b ⟨2 * i + 1, hi⟩ ∧
    J (b ⟨2 * i + 1, hi⟩) = Complex.I • b ⟨2 * i, by omega⟩ := by
  obtain ⟨x, ha, hb⟩ := h.2 i hi
  rw [ha, hb, map_smulₛₗ, hj, smul_smul]
  simp [jsign, Complex.I_mul_I]

theorem intertwines (hj : JSquare true J) (h : PairedList J b) (k : PairedList J c) :
    Intertwines J J (b.equiv c (Equiv.refl _)).toLinearMap := by
  let f := (b.equiv c (Equiv.refl _)).toLinearMap
  have hf (i) : f (b i) = c i := by simp [f]
  have hc : J.comp f = f.comp J := by
    apply b.ext
    intro j
    let i := j.val / 2
    have hi : 2 * i + 1 < m := by
      obtain ⟨n, hn⟩ := h.1
      omega
    have he : j = ⟨2 * i, by omega⟩ ∨ j = ⟨2 * i + 1, hi⟩ := by
      simp only [Fin.ext_iff]
      omega
    rcases he with he | he
    · rw [he, comp_apply, comp_apply, hf, (k.actions hj i hi).1, (h.actions hj i hi).1,
        map_smul, hf]
    · rw [he, comp_apply, comp_apply, hf, (k.actions hj i hi).2, (h.actions hj i hi).2,
        map_smul, hf]
  exact fun x ↦ LinearMap.congr_fun hc x

theorem det_one [FiniteDimensional ℂ V] (hj : JSquare true J)
    (h : PairedList J b) (k : PairedList J c) (hs : b.det c = 1 ∨ b.det c = -1) :
    b.det c = 1 := by
  obtain ⟨r, hr, he⟩ := hj.det_positive (f := b.equiv c (Equiv.refl _))
    (h.intertwines hj k)
  rw [Orientation.basis_sign] at he
  rcases hs with h₁ | h₂
  · exact h₁
  · have hh := congrArg Complex.re (he.symm.trans h₂)
    simp at hh
    linarith

end BMSZ.Counting.Standard.PairedList

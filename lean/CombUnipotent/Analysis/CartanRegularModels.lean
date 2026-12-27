import CombUnipotent.Analysis.CartanRegularSeed

/-!
# Exact compatibility for a regular spectrum and the six models
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Regular
open RootDensity ClassicalSpace Module Conjugacy Real

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {R : Signature}

omit [FiniteDimensional ℂ V] in
theorem singleton (H : Seed C R) (hc : R.copies = 1) (i : Fin R.rank) :
    Fintype.card {j // H.D.d j = exp (H.t i)} = 1 := by
  let k : Fin R.copies := ⟨0,by omega⟩
  let w : Slots R := .inl (i,k,true)
  let j := H.spectrum.enum.symm w
  have hj : H.D.d j = exp (H.t i) := by
    rw [H.spectrum.value,show H.spectrum.enum j = w from H.spectrum.enum.apply_symm_apply _]
    rfl
  have hu (l : {l // H.D.d l = exp (H.t i)}) : l = ⟨j,hj⟩ := by
    apply Subtype.ext
    apply H.spectrum.enum.injective
    change H.spectrum.enum l.val = H.spectrum.enum j
    rw [show H.spectrum.enum j = w from H.spectrum.enum.apply_symm_apply _]
    have he := l.property
    rw [H.spectrum.value] at he
    have h := exp_injective he
    generalize H.spectrum.enum l.val = a at h ⊢
    rcases a with ⟨u,v,(_|_)⟩|u
    · change -H.t u = H.t i at h
      have hi : u = i := abs_injective H.regular
        (show |H.t u| = |H.t i| by rw [← h,abs_neg])
      subst u
      exact (coord_ne H.regular i (by linarith)).elim
    · change H.t u = H.t i at h
      have hi := abs_injective H.regular (congrArg abs h)
      have hk : v = k := Fin.ext (by omega)
      rw [hi,hk]
    · change 0 = H.t i at h
      exact (coord_ne H.regular i h.symm).elim
  let : Unique {j // H.D.d j = exp (H.t i)} := ⟨⟨⟨j,hj⟩⟩,hu⟩
  exact Fintype.card_unique

theorem seed_iff (hf : R.Fits C) :
    Nonempty (Seed C R) ↔ R.rank = 0 ∨ RealCopies R C := by
  constructor
  · rintro ⟨H⟩
    by_cases h : R.rank = 0
    · exact .inl h
    refine .inr fun hc ↦ ?_
    by_contra h'
    have hj : C.ε * C.d = -1 := by
      rcases C.d_cases with hd|hd <;> rcases C.ε_cases with he|he <;> simp [he,hd] at h' ⊢
    let i : Fin R.rank := ⟨0,Nat.pos_of_ne_zero h⟩
    have he := H.D.quaternionic hj (exp (H.t i))
    rw [singleton H hc i] at he
    norm_num at he
  · rintro (h|h)
    · apply seed_of_directions hf
      rw [h]
      exact ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,
        fun _ i ↦ i.elim0,fun _ i ↦ i.elim0⟩
    · exact seed hf h

variable (R)

def orthogonalAxis (h : R.kind = .B ∨ R.kind = .D) :
    Seed (orthogonal R.p R.q) R :=
  commonAxis (R.fits_orthogonal h) (fun _ ↦ by change (1:ℂ) * 1 = 1; simp)

def symplecticAxis (h : R.kind = .C ∨ R.kind = .M) :
    Seed (symplectic R.p) R :=
  commonAxis (R.fits_symplectic h) (fun _ ↦ by change (-1:ℂ) * (-1) = 1; simp)

def quaternionicSymplecticAxis (h : R.kind = .Cstar) :
    Seed (quaternionicSymplectic (R.p/2) (R.q/2)) R :=
  commonAxis (R.fits_Cstar h) (fun hc ↦ by simp [Signature.copies,h] at hc)

def quaternionicOrthogonalAxis (h : R.kind = .Dstar) :
    Seed (quaternionicOrthogonal R.p) R :=
  commonAxis (R.fits_Dstar h) (fun hc ↦ by simp [Signature.copies,h] at hc)

end BMSZ.Analysis.Polar.Regular

import CombUnipotent.Orbit.TopChange

/-! # The unique normalized quaternionic orientation -/

noncomputable section

namespace BMSZ.Orbit.Orientation
open Module LinearMap ClassicalSpace
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {k : ℕ}
  {P : Submodule ℂ V}

def qlist (C : ClassicalSpace V) (u : Fin k ⊕ Fin k → V) :=
  quaternionicList C u ∘ (order k).symm

theorem qlist_J (hq : C.ε * C.d = -1) (u : Fin k ⊕ Fin k → V) (j : Fin k ⊕ Fin k)
    (b : Bool) : C.J (qlist C u (order k (j,b))) =
      (if b then Complex.I else -Complex.I) • qlist C u (order k (j,!b)) := by
  cases b <;> simp [qlist,quaternionicList,map_smulₛₗ,C.J_sq,hq,smul_smul,Complex.I_mul_I]

theorem qlist_intertwines (hq : C.ε * C.d = -1) (u w : Fin k ⊕ Fin k → V)
    {b b' : Basis (Fin (2*(2*k))) ℂ V} (hb : ⇑b = qlist C u) (hb' : ⇑b' = qlist C w) :
    Intertwines C.J C.J (b.equiv b' (Equiv.refl _)).toLinearMap := by
  let f := (b.equiv b' (Equiv.refl _)).toLinearMap
  have he (i) : f (qlist C u i) = qlist C w i := by simp [f,← hb,← hb']
  have hs : C.J.comp f = f.comp C.J := by
    apply b.ext
    intro i
    obtain ⟨⟨j,c⟩,rfl⟩ := (order k).surjective i
    rw [hb,comp_apply,comp_apply,he,qlist_J hq,qlist_J hq,map_smul,he]
  exact fun x ↦ LinearMap.congr_fun hs x

variable [FiniteDimensional ℂ V]

theorem unique (hq : C.ε * C.d = -1)
    (b₀ : Basis (Fin (2*(2*k))) ℂ V) {u w : Fin k ⊕ Fin k → V}
    (hu : top (gram C (qlist C u)) = 1) (hw : top (gram C (qlist C w)) = 1)
    (F : V [⋀^Fin (2*(2*k))]→ₗ[ℂ] ℂ) : F (qlist C w) = F (qlist C u) := by
  obtain ⟨b,hb⟩ := basis_of_unit b₀ hu
  obtain ⟨b',hb'⟩ := basis_of_unit b₀ hw
  have hj : JSquare true C.J := JSquare.of_classical hq
  obtain ⟨r,hr,he⟩ := hj.det_positive (f := b.equiv b' (Equiv.refl _))
    (qlist_intertwines hq u w hb hb')
  rw [basis_sign] at he
  rw [← hb] at hu ⊢
  rw [← hb'] at hw ⊢
  rcases unit_sign b hu hw with h|h
  · exact (wedge_iff b b').mpr h F
  · have hh := congrArg Complex.re (he.symm.trans h)
    simp at hh; linarith

/-- Compatibility for any preferred top wedge satisfying (6.4) and
(6.5), with no choice of coordinates left to make on the flag. -/
theorem remark_6_2_c (hp : Isotropic C P) (he : C.ε = 1) (hd : C.d = -1)
    (hk : finrank ℂ P = 2*k) (hn : finrank ℂ V = 2*(2*k)) {w : Fin k ⊕ Fin k → V}
    (hw : top (gram C (qlist C w)) = 1) :
    ∃ b : Basis (Fin (2*(2*k))) ℂ V, gram C b = anti (2*(2*k)) ∧
      (∀ i, i.val < 2*k → b i ∈ P) ∧ ∀ F : V [⋀^Fin (2*(2*k))]→ₗ[ℂ] ℂ, F (qlist C w) = F b := by
  obtain ⟨b,u,hb,hm,hu⟩ := compatible hp he hd hk hn
  have hs : top (gram C (qlist C u)) = 1 := by
    rw [gram_change C b,(wedge_iff b (qlist C u)).mp hu,hb,flag_unit,one_mul,one_mul]
  exact ⟨b,hb,hm,fun F ↦ (unique (by rw [he,hd,one_mul]) b hs hw F).trans (hu F)⟩

end BMSZ.Orbit.Orientation

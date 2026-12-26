import CombUnipotent.Specht.PieriRestriction
import CombUnipotent.CountingProof.Pieri

/-! # Restriction for the horizontal and vertical strips of Counting (8.16) -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Equiv
variable {P Q : YoungDiagram} {a n : ℕ}

theorem horizontal_cells : Horizontal P Q ↔ HorizontalStrip P Q := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro x hx
      exact YoungDiagram.mem_iff_lt_colLen.mpr
        ((YoungDiagram.mem_iff_lt_colLen.mp hx).trans_le (h x.2).1)
    · rintro ⟨i,j⟩ hi ni ⟨k,l⟩ hk nk (e : j = l)
      subst l
      simp only [YoungDiagram.mem_iff_lt_colLen] at hi ni hk nk
      have := h j
      exact Prod.ext (by omega) rfl
  · rintro ⟨le,h⟩ j
    refine ⟨colLen_mono le _,?_⟩
    by_contra! hn
    have bad := h (P.colLen j,j) (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      (by simp [YoungDiagram.mem_iff_lt_colLen]) (P.colLen j+1,j)
      (YoungDiagram.mem_iff_lt_colLen.mpr hn)
      (by simp [YoungDiagram.mem_iff_lt_colLen]) rfl
    simp at bad

theorem vertical_cells : Vertical P Q ↔ HorizontalStrip P.transpose Q.transpose := by
  rw [← horizontal_cells]
  simp only [Vertical,Horizontal,YoungDiagram.colLen_transpose]

/-- Restrict along any embedding, so that the complementary symmetric group
acts trivially. This is independent of the placement of the added letters. -/
theorem row_restriction (s : Tableau a P) (t : Tableau n Q) (hs : Horizontal P Q)
    (i : Fin a ↪ Fin n) :
    ∃ F : Specht t →ₗ[ℂ] Specht s, F ≠ 0 ∧
      ∀ (g : Perm (Fin n)) (h : Perm (Fin a)), (∀ k, g (i k) = i (h k)) →
        ∀ x, F (spechtRep t g x) = spechtRep s h (F x) := by
  have hc := horizontal_cells.mp hs
  let j := tableauInclusion s t hc.1
  obtain ⟨F,hF,hf⟩ := pieri_strip_restriction s t hc
  obtain ⟨r,hr⟩ := Perm.exists_extending_pair i j i.injective j.injective
  refine ⟨F.comp (spechtRep t r),?_,?_⟩
  · intro he
    apply hF
    apply LinearMap.ext
    intro x
    have := LinearMap.congr_fun he (spechtRep t r⁻¹ x)
    simpa only [LinearMap.comp_apply,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,
      map_one,one_apply_eq_self,LinearMap.zero_apply] using this
  · intro g h hg x
    have hi (k : Fin a) : (r * g * r⁻¹) (j k) = j (h k) := by
      rw [← hr,Perm.mul_apply,show r⁻¹ (r (i k)) = i k from r.symm_apply_apply _,Perm.mul_apply,hg,hr]
    simpa only [LinearMap.comp_apply,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right,
      mul_assoc,inv_mul_cancel,mul_one] using hf _ h hi (spechtRep t r x)

/-- The other strip uses the sign on the *complement*, the product
of the two signs because one is its own inverse. -/
theorem column_restriction (s : Tableau a P) (t : Tableau n Q) (hs : Vertical P Q)
    (i : Fin a ↪ Fin n) :
    ∃ F : Specht t →ₗ[ℂ] Specht s, F ≠ 0 ∧
      ∀ (g : Perm (Fin n)) (h : Perm (Fin a)), (∀ k, g (i k) = i (h k)) →
        ∀ x, F (spechtRep t g x) = (signC g * signC h) • spechtRep s h (F x) := by
  obtain ⟨p⟩ := specht_sign_transpose s
  obtain ⟨q⟩ := specht_sign_transpose t
  obtain ⟨F,hF,hf⟩ := row_restriction (transposeTableau s) (transposeTableau t)
    (horizontal_cells.mpr (vertical_cells.mp hs)) i
  let G := p.toLinearEquiv.symm.toLinearMap.comp (F.comp q.toLinearEquiv.toLinearMap)
  have eq (v) : p (G v) = F (q v) := p.apply_symm_apply _
  refine ⟨G,?_,?_⟩
  · intro hz
    apply hF
    apply LinearMap.ext
    intro x
    have := eq (q.symm x)
    rw [hz,LinearMap.zero_apply,map_zero,q.apply_symm_apply] at this
    exact this.symm
  · intro g h hg x
    have hq : q (spechtRep t g x) = signC g • spechtRep (transposeTableau t) g (q x) :=
      LinearMap.congr_fun (q.toIntertwiningMap.isIntertwining' g) x
    have hp : p (spechtRep s h (G x)) =
        signC h • spechtRep (transposeTableau s) h (p (G x)) :=
      LinearMap.congr_fun (p.toIntertwiningMap.isIntertwining' h) (G x)
    apply p.toLinearEquiv.injective
    change p _ = p _
    rw [eq,hq,map_smul,hf g h hg,map_smul,hp,eq,smul_smul,
      mul_assoc,signC_mul_self,mul_one]

end BMSZ.Counting.Pieri

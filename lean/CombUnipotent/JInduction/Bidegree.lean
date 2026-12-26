import CombUnipotent.JInduction.Forms

/-! # Bidegrees of signed forms in two disjoint sets of variables -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Roots

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {d r s n : ℕ}
open Sum

abbrev SplitMon (I J : Type) [Fintype I] [Fintype J] (d : ℕ) :=
  Σ r : Fin (d+1), Mon I r.val × Mon J (d-r.val)

def paste (z : SplitMon I J d) : Mon (I ⊕ J) d :=
  ⟨Sum.elim z.2.1.val z.2.2.val, by
    rw [Fintype.sum_sum_type]
    change (∑ i, z.2.1.val i) + (∑ j, z.2.2.val j) = d
    rw [z.2.1.prop, z.2.2.prop]
    omega⟩

theorem paste_bijective : Function.Bijective (paste (I := I) (J := J) (d := d)) := by
  constructor
  · rintro ⟨r,a,b⟩ ⟨s,c,k⟩ he
    have hl : a.val = c.val := funext fun i ↦ congrArg (fun x ↦ x.val (inl i)) he
    have hr : b.val = k.val := funext fun j ↦ congrArg (fun x ↦ x.val (inr j)) he
    have hrs : r = s := Fin.ext (a.prop.symm.trans ((congrArg (fun f ↦ ∑ i, f i) hl).trans c.prop))
    subst s
    rw [show a = c from Subtype.ext hl, show b = k from Subtype.ext hr]
  · intro a
    have ha := a.prop
    rw [Fintype.sum_sum_type] at ha
    let r : Fin (d+1) := ⟨∑ i : I, a.val (inl i), by omega⟩
    refine ⟨⟨r, ⟨a.val ∘ inl,rfl⟩, ⟨a.val ∘ inr,?_⟩⟩,Subtype.ext (funext ?_)⟩
    · simp only [Function.comp_apply, r]
      omega
    · rintro (i|j) <;> rfl

theorem paste_phase (g : SignedPerm I) (h : SignedPerm J) (z : SplitMon I J d) :
    phaseAt (blocks (g,h)) (paste z) = phaseAt g z.2.1 * phaseAt h z.2.2 := by
  rw [phaseAt, Fintype.prod_sum_type]
  rfl

theorem paste_fixed (g : SignedPerm I) (h : SignedPerm J) (z : SplitMon I J d) :
    pull (paste z) (blocks (g,h)).π = paste z ↔
      pull z.2.1 g.π = z.2.1 ∧ pull z.2.2 h.π = z.2.2 := by
  constructor
  · intro h
    exact ⟨Subtype.ext (funext fun i ↦ congrArg (fun a ↦ a.val (inl i)) h),
      Subtype.ext (funext fun j ↦ congrArg (fun a ↦ a.val (inr j)) h)⟩
  · rintro ⟨hl,hr⟩
    refine Subtype.ext (funext ?_)
    rintro (i|j)
    · exact congrArg (fun a ↦ a.val i) hl
    · exact congrArg (fun a ↦ a.val j) hr

theorem paste_diagonal (g : SignedPerm I) (h : SignedPerm J) (z : SplitMon I J d) :
    diagonal (blocks (g,h)) (paste z) = diagonal g z.2.1 * diagonal h z.2.2 := by
  simp only [diagonal, paste_phase, paste_fixed, ite_mul, mul_ite, zero_mul, mul_zero, ite_and]
  split_ifs <;> rfl

/-- Character of the restriction as the sum of the bihomogeneous pieces. -/
theorem poly_blocks (g : SignedPerm I) (h : SignedPerm J) (d : ℕ) :
    (poly (I ⊕ J) d).character (blocks (g,h)) =
      ∑ r : Fin (d+1), (poly I r.val).character g * (poly J (d-r.val)).character h := by
  simp only [poly_trace]
  rw [← Equiv.sum_comp (Equiv.ofBijective paste paste_bijective),
    Fintype.sum_sigma]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ paste_diagonal g h ⟨r,a,b⟩

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]

theorem separate (f : G → ℂ) (k : H → ℂ) :
    mean (fun p : G × H ↦ f p.1 * k p.2) = mean f * mean k := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  simpa only [mean_eq, average] using average_prod f k

theorem poly_average (φ : G →* SignedPerm I) (ψ : H →* SignedPerm J)
    (f : G → ℂ) (k : H → ℂ) (d : ℕ) :
    mean (fun p : G × H ↦ (poly (I ⊕ J) d).character (join φ ψ p) * (f p.1 * k p.2)) =
      ∑ r : Fin (d+1), mean (fun g ↦ (poly I r.val).character (φ g) * f g) *
        mean (fun h ↦ (poly J (d-r.val)).character (ψ h) * k h) := by
  have he (x : G × H) : join φ ψ x = blocks (φ x.1,ψ x.2) := rfl
  simp only [he, poly_blocks, sum_mul, mean_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← separate]
  exact congrArg mean (funext fun p ↦ mul_mul_mul_comm _ _ _ _)

theorem poly_induced (φ : G →* SignedPerm I) (ψ : H →* SignedPerm J)
    (χ : G →* ℂ) (ξ : H →* ℂ) (d : ℕ) :
    inducedMultiplicity (join φ ψ) (pairChar χ ξ) (poly (I ⊕ J) d) =
      ∑ r : Fin (d+1), inducedMultiplicity φ χ (poly I r.val) *
        inducedMultiplicity ψ ξ (poly J (d-r.val)) := by
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_sum, Nat.cast_mul, mean_mult]
  exact poly_average φ ψ (fun g ↦ χ g⁻¹) (fun h ↦ ξ h⁻¹) d

end BMSZ.Counting.JInduction

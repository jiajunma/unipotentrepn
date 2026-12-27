import CombUnipotent.Theory.GenuineCartanPull

/-! # Why compact normalizers fix the phase on the whole Cartan -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

variable {n : ℕ} {x y : Param (Fin n)} {g : SignedPerm (Fin n)}

theorem decompose (t : group n) : ∃ u v : group n, (torus n u)^2 = 1 ∧ t = u * v ^ 2 := by
  let a := torus n t
  let b : Torus n := fun i ↦ Units.mk0 (Real.sqrt |(a i).val|)
    (Real.sqrt_pos.mpr (abs_pos.mpr (a i).ne_zero)).ne'
  have hb : (b^2)^2 = a^2 := by
    funext i
    apply Units.ext
    simp only [Pi.pow_apply]
    change ((Real.sqrt |(a i).val|)^2)^2 = _
    rw [Real.sq_sqrt (abs_nonneg _),sq_abs]
    exact (map_pow (Units.coeHom ℝ) _ _).symm
  obtain ⟨v,hv⟩ := onto n b
  refine ⟨t / v^2,v,?_,(div_mul_cancel _ _).symm⟩
  rw [map_div,map_pow,hv,div_pow,hb]
  exact div_self' _

variable {G : Type} [Group G] {K : Subgroup G} {χ : K →* ℂ}
    {j : group n →* G}

/-- Compatibility with a character of the *whole* compact subgroup on
the inverse image of the sign coordinates. -/
def CompactLine (j : group n →* G) (χ : K →* ℂ) : Prop :=
  ∀ t, (torus n t)^2 = 1 → ∃ k : K, k.val = j t ∧ χ k = phase n t

/-- Conjugation is specified on the ordinary coordinates, allowing
an arbitrary choice of lift on the two sheets. -/
def Over (j : group n →* G) (w : K) (g : SignedPerm (Fin n)) : Prop :=
  ∀ t, ∃ u, w.val * j t = j u * w.val ∧ torus n u = pull g (torus n t)

variable {w : K}

theorem on_signs (c : CompactLine j χ) (h : Over j w g) (t : group n)
    (ht : (torus n t)^2 = 1) : w.val * j t = j (change g t) * w.val := by
  obtain ⟨u,he,hu⟩ := h t
  have hu' : (torus n u)^2 = 1 := by rw [hu,← map_pow,ht,map_one]
  obtain ⟨k,hk,ck⟩ := c t ht
  obtain ⟨l,hl,cl⟩ := c u hu'
  have hw : w * k = l * w := Subtype.ext (by
    change w.val * k.val = l.val * w.val
    rw [hk,hl,he])
  have hz := congrArg χ hw
  rw [map_mul,map_mul,ck,cl,mul_comm _ (χ w)] at hz
  have hz' := mul_left_cancel₀ (IsUnit.ne_zero (IsUnit.map χ (Group.isUnit w))) hz
  rw [he,ext (a := u) (b := change g t) hu hz'.symm]

/-- On squares the sign ambiguity disappears without using a choice
of logarithm or a topological splitting. -/
theorem on_squares (h : Over j w g) (t : group n) :
    w.val * j (t^2) = j (change g (t^2)) * w.val := by
  obtain ⟨u,he,hu⟩ := h t
  have hp : u^2 = change g (t^2) := by
    rw [map_pow]
    apply ext
    · rw [map_pow,map_pow,hu,coordinates]
    rw [map_pow,map_pow,square,square,hu,coordinates]
  rw [← hp,pow_two,pow_two,map_mul,map_mul,← mul_assoc,he,mul_assoc,he,mul_assoc]

/-- The action of any compact normalizer above the signed permutation
is forced by the compact half determinant and the square law. -/
theorem actual (c : CompactLine j χ) (h : Over j w g) (t : group n) :
    w.val * j t = j (change g t) * w.val := by
  obtain ⟨u,v,hu,rfl⟩ := decompose t
  rw [map_mul,map_mul,map_mul,← mul_assoc,on_signs c h u hu,mul_assoc,on_squares h v,mul_assoc]

end BMSZ.Theory.GenuineCartan

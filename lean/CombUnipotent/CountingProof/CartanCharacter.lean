import CombUnipotent.CountingProof.CartanImaginary

/-! # The two defining properties of the imaginary sign character of Section 4 -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

namespace Quaternionic
open Finset

theorem centralizes (g : SignedPerm (Doubled I)) :
    g ∈ H I ↔ g * permute (swap I) = permute (swap I) * g := by
  constructor
  · intro hg
    obtain ⟨p,h⟩ := (mem_H.mp hg).1
    have hh := (mem_H.mp hg).2
    apply SignedPerm.ext
    · apply Equiv.ext
      rintro ⟨i,_|_⟩
      · exact Prod.ext ((h (i,true)).trans (h (i,false)).symm) (other_bit ⟨g,hg⟩ i)
      · exact Prod.ext ((h (i,false)).trans (h (i,true)).symm)
          (by change (g.π (i,false)).2 = !(g.π (i,true)).2; simpa only [Bool.not_not] using
            (congrArg Bool.not (other_bit ⟨g,hg⟩ i)).symm)
    funext ⟨i,b⟩
    simp only [mul_sign,permute_perm,permute_sign,mul_one,one_mul,swap_apply]
    exact (hh _).trans (hh (i,b)).symm
  · intro hg
    have h (i) : g.π (i,true) = swap I (g.π (i,false)) :=
      congrArg (fun v : SignedPerm (Doubled I) ↦ v.π (i,false)) hg
    let p (i : I) := (g.π (i,false)).1
    have hp (x : Doubled I) : (g.π x).1 = p x.1 := by
      rcases x with ⟨i,_|_⟩
      · rfl
      · rw [h]; rfl
    have hi : Function.Injective p := by
      intro i j he
      by_cases hb : (g.π (i,false)).2 = (g.π (j,false)).2
      · exact congrArg Prod.fst (g.π.injective (Prod.ext he hb))
      have hx : g.π (i,true) = g.π (j,false) :=
        (h i).trans (Prod.ext he (Bool.eq_not_of_ne (Ne.symm hb)).symm)
      exact congrArg Prod.fst (g.π.injective hx)
    have hs : Function.Surjective p := by
      intro j
      obtain ⟨x,hx⟩ := g.π.surjective (j,false)
      exact ⟨x.1,(hp x).symm.trans (congrArg Prod.fst hx)⟩
    refine ⟨⟨Equiv.ofBijective p ⟨hi,hs⟩,hp⟩,?_⟩
    rintro ⟨i,_|_⟩
    · rfl
    · have he := congrArg (fun v : SignedPerm (Doubled I) ↦ v.ε (i,false)) hg
      simpa using he

variable [Fintype I] [DecidableEq I]

/-- Reflections act by minus one. Stabilizers of the positive
imaginary roots act trivially. -/
def ImaginarySign (χ : H I →* ℂ) : Prop :=
  (∀ i, χ (reflect i) = -1) ∧ (∀ g, (∀ i, direction g i = 1) → χ g = 1)

theorem etaStar_unique (χ : H I →* ℂ) : ImaginarySign χ ↔ χ = etaStar := by
  refine ⟨fun h ↦ ?_,by rintro rfl; exact ⟨reflection_sign,preserve_sign⟩⟩
  have aux (S : Finset I) : ∀ g : H I, (∀ j, j ∉ S → direction g j = 1) → χ g = etaStar g := by
    induction S using Finset.induction_on with
    | empty =>
      intro g hg
      have he (j : I) := hg j (notMem_empty _)
      rw [h.2 _ he,preserve_sign _ he]
    | @insert i S hi ih =>
      intro g hg
      rcases direction_sign g i with hs|hs
      · exact ih g fun j hj ↦ by
          by_cases he : j = i
          · exact he.symm ▸ hs
          · exact hg j (by simp [he,hj])
      have he := ih (g * reflect i) (fun j hj ↦ by
        rw [direction_mul]
        by_cases he : j = i
        · subst j; simp [hs]
        · rw [hg j (by simp [hj,he]),ite_eq_right he,one_mul])
      rw [map_mul,map_mul,h.1,reflection_sign] at he
      exact mul_right_cancel₀ (by norm_num : (-1:ℂ) ≠ 0) he
  exact MonoidHom.ext fun g ↦ aux univ g (by simp)

end Quaternionic

end BMSZ.Counting.Paired

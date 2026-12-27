import CombUnipotent.Theory.FineExteriorOrthogonal

/-! # Lifting sign reversals through the compact Levi projection -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard block signDet Piece realCharacter)
open Matrix TypeA
variable {b : DualPart} {hb : b.SortedGE} {I : Type} [LinearOrder I] [Fintype I]

omit [Fintype I] in
/-- Each single-coordinate reflection occurs in the orthogonal part
of the actual real parabolic, including in a nontrivial Levi block. -/
theorem reflection (e : I ≃ Slots b) (i : I) :
    ∃ q : standard b ℝ, Orth q ∧ projected e q = flip i := by
  let d : Slots b → ℝ := fun j ↦ if j = e i then -1 else 1
  let M := Matrix.diagonal d
  have hM : M * M = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hs : (fun j ↦ d j * d j) = fun _ ↦ 1 := by
      funext j
      by_cases hj : j = e i <;> simp [d,hj]
    rw [hs,Matrix.diagonal_one]
  let g : GL (Slots b) ℝ := ⟨M,M,hM,hM⟩
  have hg : g ∈ standard b ℝ := by
    intro j k h
    exact Matrix.diagonal_apply_ne d (fun he ↦ (ne_of_gt h) (congrArg Sigma.fst he))
  refine ⟨⟨g,hg⟩,?_,?_⟩
  · change M.transpose = M
    ext j k
    by_cases h : j = k <;> simp [M,h,eq_comm]
  · ext j k
    change (M (e j) (e k) : ℂ) = _
    simp [M,d,flip,Matrix.diagonal_apply]
    split_ifs <;> simp

variable {H K G : Type} [Group H] [Group K] [Group G]
    {e : I ≃ Slots b} {r : H →* K} {ρ : K →* Matrix I I ℂ}

/-- The projected compact Levi is the orthogonal part of the real
standard parabolic. Its map to the parabolic can have a deck kernel. -/
structure Projection (e : I ≃ Slots b) (r : H →* K) (ρ : K →* Matrix I I ℂ) where
  q : H →* standard b ℝ
  orth : ∀ h, Orth (q h)
  onto : ∀ x : standard b ℝ, Orth x → ∃ h, q h = x
  matrix : ∀ h, ρ (r h) = projected e (q h)

namespace Projection
variable (Q : Projection e r ρ)

include Q in
theorem levi : Levi (label e) r ρ := by
  constructor
  · intro h
    rw [Q.matrix]
    exact (Q.orth h).diagonal _
  · intro i
    obtain ⟨x,hx,hf⟩ := reflection e i
    obtain ⟨h,hh⟩ := Q.onto x hx
    exact ⟨h,by rw [Q.matrix,hh,hf]⟩

variable (p : AR (diagram b hb)) (χ : K →* ℂ)

/-- The restriction of the inducing character of (2.4), with the same
twist as the K-type, is precisely the character in the minor calculation. -/
theorem restriction :
    (fun h ↦ χ (r h) * realCharacter p (Q.q h)) =
      inducing (label e) (fun j ↦ p.sign j) r ρ χ := by
  funext h
  rw [(Q.orth h).sign e,inducing,Q.matrix]

variable [TopologicalSpace K] {i : K →* G} {X : Action G}
    (P : Picture i r (fun h ↦ χ (r h) * realCharacter p (Q.q h)) X)
    (hρ : Continuous ρ) (hχ : Continuous χ)

include P hρ hχ

/-- The precise index and the total multiplicity for one GL painting. -/
theorem multiplicity :
    (∀ l, FiniteDimensional ℂ (Hom i (types ρ χ l) X)) ∧
    (∀ l, Module.finrank ℂ (Hom i (types ρ χ l) X) =
      if l.val = ∑ j : Fin b.length, (if p.sign j then 0 else b.get j) then 1 else 0) ∧
    mass i (types ρ χ) X = 1 := by
  rw [Q.restriction p χ] at P
  refine ⟨P.types_finite,?_,P.types_mass Q.levi hρ hχ⟩
  intro l
  rw [P.types_rank Q.levi hρ hχ,← label_position e p]
  simp only [Fin.ext_iff]

end Projection

end BMSZ.Theory.FineExterior

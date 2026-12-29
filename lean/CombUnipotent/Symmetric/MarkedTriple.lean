import CombUnipotent.Symmetric.MarkedLineConjugacy
import CombUnipotent.Symmetric.MarkedOrderTransport

/-! # Simultaneous conjugation in the matrix model of Counting, Definition 4.2 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Cartan _root_.BMSZ.Counting.Symmetric.Marked.Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]

/-- A presentation of the three entries. The basis specifies a line centralizer.
The family is indexed by translates of a fixed weight in abstract coordinates. -/
structure Triple (n : ℕ) (ρ : G →* W ≃ₗ[ℂ] W) where
  B : Basis (Fin n) ℂ W
  order : S n
  χ : (Fin n → ℤ) → (lineGroup B ρ →* ℂ)

variable {n : ℕ} {ρ : G →* W ≃ₗ[ℂ] W} (P Q : Triple n ρ)

abbrev Triple.H := lineGroup P.B ρ

/-- Transport the dual Cartan map by the inverse transpose of matrix conjugation. -/
def Triple.Along (g : G) : Prop :=
  ∀ d : diagonalLie P.B, ∃ e : diagonalLie Q.B, (ρ g).conj d.val = e.val ∧
    ∀ w, xiDual Q.B Q.order w e = xiDual P.B P.order w d

def Triple.Agrees (g : G) : Prop :=
  ∀ ν (z : P.H) (t : Q.H), g * z.val * g⁻¹ = t.val → P.χ ν z = Q.χ ν t

def Triple.Conjugate : Prop :=
  ∃ g : G, P.H.map (MulAut.conj g).toMonoidHom = Q.H ∧ P.Along Q g ∧ P.Agrees Q g

theorem Triple.along_iff {σ : S n} {g : G} (hg : Carries P.B Q.B σ (ρ g)) :
    P.Along Q g ↔ Q.order * σ = P.order := by
  rw [← carries_xiDual_iff P.order Q.order P.B Q.B σ]
  constructor
  · intro h w d
    obtain ⟨e, he, hχ⟩ := h d
    have eq : lineEquiv P.B Q.B σ d = e := Subtype.ext ((lineEquiv_conj hg d).trans he)
    rw [eq, hχ]
  · exact fun h d ↦ ⟨_, (lineEquiv_conj hg d).symm, fun w ↦ h w d⟩

theorem Triple.agrees_iff {T U : Type*} [Group T] [Group U] {g : G}
    (s : T ≃* P.H) (t : U ≃* Q.H) (k : T → U)
    (h : ∀ z, g * (s z).val * g⁻¹ = (t (k z)).val) :
    P.Agrees Q g ↔ ∀ ν z, P.χ ν (s z) = Q.χ ν (t (k z)) := by
  constructor
  · exact fun e ν z ↦ e ν _ _ (h z)
  · intro e ν z y hy
    obtain ⟨z, rfl⟩ := s.surjective z
    have he : y = t (k z) := Subtype.ext (hy.symm.trans (h z))
    rw [he, e]

theorem Triple.conjugate_iff (hc : Separates Q.B ρ) :
    P.Conjugate Q ↔
      ∃ (σ : S n) (g : G), Carries P.B Q.B σ (ρ g) ∧ Q.order * σ = P.order ∧ P.Agrees Q g := by
  constructor
  · rintro ⟨g, h, hd, hχ⟩
    obtain ⟨σ, hg⟩ := ((conjugates_iff_map P.B Q.B ρ g).mpr h).permutation hc
    exact ⟨σ, g, hg, (P.along_iff Q hg).mp hd, hχ⟩
  · rintro ⟨σ, g, hg, ho, hχ⟩
    exact ⟨g, (conjugates_iff_map P.B Q.B ρ g).mp hg.conjugates,
      (P.along_iff Q hg).mpr ho, hχ⟩

end BMSZ.Counting.Symmetric.Marked

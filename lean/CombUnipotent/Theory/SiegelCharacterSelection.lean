import CombUnipotent.Theory.SiegelCharacterFactors

/-! # Construction of the whole family from a single metaplectic character -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} (P : F.SiegelFactors)
variable (u : F.Coordinates k)

/-- A single genuine quartic character is needed only for the metaplectic
cover. The other cases have canonical base characters. -/
def Seed (u : F.Coordinates k) : Prop :=
  s = .B → ∃ ψ, u.frame.native.Natural ψ

theorem initial (h : Seed u) :
    ∃ ψ, u.frame.native.Natural ψ ∧ (s = .D → ψ = 1) := by
  by_cases hb : s = .B
  · obtain ⟨ψ,hψ⟩ := h hb
    exact ⟨ψ,hψ,fun hd ↦ nomatch hb.symm.trans hd⟩
  by_cases hd : s = .D
  · subst s
    exact ⟨1,⟨continuous_const,fun _ ↦ one_pow 2,fun e ↦ nomatch e⟩,fun _ ↦ rfl⟩
  obtain ⟨ψ,hψ,_⟩ := u.frame.native.natural_unique hb hd
  exact ⟨ψ,hψ,fun e ↦ (hd e).elim⟩

def indexedCharacter (ψ : u.frame.native.large →* ℂ) (i : Characters s) :=
  if i.val = 0 then ψ else ψ * sign u.frame.native

theorem indexed_natural {ψ : u.frame.native.large →* ℂ} (h : u.frame.native.Natural ψ)
    (i : Characters s) : u.frame.native.Natural (indexedCharacter u ψ i) := by
  unfold indexedCharacter
  split
  · exact h
  · rename_i hi
    apply natural_twist _ _ h
    by_contra hs
    have := i.isLt
    simp only [hs,↓reduceIte] at this
    omega

theorem indexed_injective (hn : 0 < R.sig.dim) (ψ : u.frame.native.large →* ℂ) :
    Function.Injective (indexedCharacter u ψ) := by
  intro i j h
  by_contra he
  have hi := i.isLt
  have hj := j.isLt
  by_cases hs : s = .B ∨ s = .D
  · simp only [hs,↓reduceIte] at hi hj
    have hne := different u.frame.native hs hn ψ
    unfold indexedCharacter at h
    split at h <;> split at h
    · exact he (Fin.ext (by omega))
    · exact hne h
    · exact hne h.symm
    · exact he (Fin.ext (by omega))
  · simp only [hs,↓reduceIte] at hi hj
    exact he (Fin.ext (by omega))

/-- A normalized section model for each permissible character suffices.
There is no extra choice of an ordering of the two characters. -/
def fromSections (hn : 0 < R.sig.dim) (h : Seed u)
    (L : ∀ ψ, u.frame.native.Natural ψ →
      Σ X : Sections R, ScalarSection u ψ X) : F.SiegelFactors :=
  let ψ := (initial u h).choose
  let m := indexed_natural u (initial u h).choose_spec.1
  { k := k
    chart := u
    ψ := indexedCharacter u ψ
    natural := m
    distinct := indexed_injective u hn ψ
    series := fun i ↦ (L _ (m i)).1
    normalized := fun i ↦ (L _ (m i)).2 }

end BMSZ.Theory.SiegelCharacter

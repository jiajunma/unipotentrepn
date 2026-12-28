import CombUnipotent.Theory.SiegelMinorTensor

/-! # The classical Peter-Weyl inputs in terms of the minor coefficients -/

noncomputable section

namespace BMSZ.Theory.SiegelMinor
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

variable {χ : R.native.K →* ℂ} {D : Components L χ} {b : Bool}
  {A₀ : Operators D b} {V W : Submodule ℂ L.X} {n N : ℕ} {x : Fin n → ℕ} {j : Fin n}

namespace Columns
variable {B} (G : Columns B A₀ n)

theorem fixed (h : G.shape 0 V) (v) (hv : v ∈ V) (k : R.native.K) (hk : χ k = 1) :
    L.τ k.val v = v := by
  have he : read B v ∈ values B V := ⟨v,hv,rfl⟩
  rw [h 0 (fun _ ↦ le_rfl)] at he
  apply B.inj
  ext1 a
  rw [SiegelBarrier.shift]
  let T : Submodule ℂ (R.native.K → ℂ) :=
    { carrier := {f | f (a*k) = f a}
      add_mem' := fun hf hg ↦ congrArg₂ (· + ·) hf hg
      zero_mem' := rfl
      smul_mem' := fun c _ hf ↦ congrArg (c • ·) hf }
  have ht : Submodule.span ℂ (Set.range (G.orbit 0 0)) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    change G.orbit 0 0 r (a*k) = G.orbit 0 0 r a
    simp only [orbit,basis,word,Finset.range_zero,Finset.prod_empty,SiegelComponent.mask,
      map_mul χ,hk,mul_one]
  exact ht he

/-- Peter-Weyl and the scalar compact Casimir on a single component.
This requires every simple type to be realized as coefficients of
the indicated highest vector and every dominant type to occur. -/
structure PeterWeyl : Prop where
  one : D.Multiplicity
  classify : ∀ V, V ≤ D.primary → TypeOf L χ V → ∃ x, Antitone x ∧ G.shape x V
  occurs : ∀ x, Antitone x → ∃ V ≤ D.primary, TypeOf L χ V ∧ G.shape x V
  value : ∀ x, Antitone x → ∀ V, G.shape x V → scalar A₀.C V (eigenvalue b x)

def compact (H : G.PeterWeyl) : SiegelCasimir.Compact A₀ n where
  label := fun x V ↦ Antitone x ∧ G.shape x V
  unique := H.one
  classify := by
    intro V h t
    obtain ⟨x,hx,he⟩ := H.classify V h t
    exact ⟨x,hx,hx,he⟩
  trivial := fun _ he ↦ G.fixed he.2
  value := fun x V h ↦ H.value x h.1 V h.2
  tensor := by
    intro x hx j hj hy V _ _ hv
    obtain ⟨W,hw,ht,hl⟩ := H.occurs (down x j) hy
    exact ⟨W,hw,ht,⟨hy,hl⟩,G.both hx hj hy hv.2 hl⟩

end Columns

end BMSZ.Theory.SiegelMinor

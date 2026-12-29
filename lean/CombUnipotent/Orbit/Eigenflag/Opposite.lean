import CombUnipotent.Orbit.Eigenflag.CartanExchange

/-! # The opposite choice on the central fibre and its composite with L -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

open SYD BMSZ.Analysis

variable {s : Kind} {E F : SYD}

/-- In a singleton fibre the opposite choice is the same
plane. In a two-point fibre it is the other one. This is a
relation on the central flags, before studying a deformation. -/
def opposite (C : ClassicalSpace V) (T : Module.End ℂ V) (xs : DualPart)
    (k : ℕ) (P Q : Submodule ℂ V) : Prop :=
  admissible C T xs k P ∧ admissible C T xs k Q ∧
  ∀ R, admissible C T xs k R → R = P ∨ R = Q

/-- Fixed points for taking the opposite choice and then acting by L. -/
def fixed_choice (C : ClassicalSpace V) (T : Module.End ℂ V) (xs : DualPart)
    (k : ℕ) (P : Submodule ℂ V) : Prop :=
  ∃ Q, opposite C T xs k P Q ∧ Q.map C.L = P

theorem opposite_iff (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) {Q : Submodule ℂ V} :
    opposite C T xs k P Q ↔ admissible C T xs k P ∧ admissible C T xs k Q ∧
      (Q ≠ P ↔ exceptional o k xs = true) := by
  obtain ⟨U,W,hn,h⟩ := top_flags hp hk h₂ he ht hc
  simp only [opposite,h,← hn]
  constructor
  · rintro ⟨hP,hQ,ha⟩
    have hu := ha U (.inl rfl)
    have hw := ha W (.inr rfl)
    exact ⟨hP,hQ,by grind⟩
  · rintro ⟨hP,hQ,ha⟩
    exact ⟨hP,hQ,by grind⟩

theorem fixed_choice_iff (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) :
    fixed_choice C T (cols E) k P ↔ admissible C T (cols E) k P ∧
      (exceptional (orthogonal s) k (cols E) = true → split_sign C T (position (cols E) k)) := by
  have h₂ := permitted_second hp
  have ho {Q : Submodule ℂ V} := opposite_iff (P := P) (Q := Q) hp.typed.partition hp.positive
    h₂ hr.sign ht.1 hc
  constructor
  · rintro ⟨Q,hQ,hf⟩
    obtain ⟨h,_,hne⟩ := (ho (Q := Q)).mp hQ
    refine ⟨h,fun he ↦ (cartan_exchange_iff hr hp ht hc he h).mp ?_⟩
    have eq : P.map C.L = Q := by rw [← hf,cartan_square]
    rwa [eq,hne]
  · rintro ⟨h,hg⟩
    have h' := cartan_flag hp.typed.partition hp.positive h₂ ht hc h
    refine ⟨_,(ho (Q := P.map C.L)).mpr ⟨h,h',?_,?_⟩,cartan_square C P⟩
    · intro hn
      by_contra! he
      have he' := Bool.eq_false_iff.mpr he
      have ha {R : Submodule ℂ V} :=
        ordinary_flag (P := R) hp.typed.partition hp.positive h₂ ht.1 hc he'
      exact hn ((ha.mp h').trans (ha.mp h).symm)
    · intro he
      exact (cartan_exchange_iff hr hp ht hc he h).mpr (hg he)

end BMSZ.Orbit.Eigenflag

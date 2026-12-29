import CombUnipotent.AC.OrbitTests

/-! # Independent coordinates over independent fibres -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}



open MvPolynomial

variable {A ι κ : Type} {S T : Set A} {f : A → ι → ℂ} {g : A → κ → ℂ}

theorem Dominant.mono (h : Dominant S f) (he : S ⊆ T) : Dominant T f :=
  fun p hp ↦ h p (fun _ hx ↦ hp _ (he hx))

theorem Dominant.cover [Fintype κ] (h : Dominant S f) (U : κ → Set A)
    (hu : ∀ x ∈ S, ∃ i, x ∈ U i) : ∃ i, Dominant (U i) f := by
  by_contra! h₀
  unfold Dominant at h₀
  push Not at h₀
  choose p hp hn using h₀
  apply (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hn i) : ∏ i, p i ≠ 0)
  apply h
  intro x hx
  obtain ⟨i,hi⟩ := hu _ hx
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hp i x hi)

/-- A relation on the dense set extends after any polynomial substitution. -/
theorem Dominant.extend (h : Dominant S f) (p : MvPolynomial κ ℂ)
    (L : κ → MvPolynomial ι ℂ)
    (hp : ∀ x ∈ S, eval (fun i ↦ eval (f x) (L i)) p = 0) (z : ι → ℂ) :
    eval (fun i ↦ eval z (L i)) p = 0 := by
  have he (w : ι → ℂ) : eval w (aeval L p) = eval (fun i ↦ eval w (L i)) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q ih jh => rw [map_add,map_add,ih,jh,map_add]
    | mul_X p i ih => rw [map_mul,map_mul,ih,aeval_X,map_mul,eval_X]
  have hz := h (aeval L p) (fun x hx ↦ (he _).trans (hp _ hx))
  rw [← he,hz,map_zero]

theorem Dominant.joint (h : Dominant T f)
    (hf : ∀ x ∈ T, Dominant {y ∈ S | f y = f x} g) :
    Dominant S (fun x ↦ Sum.elim (f x) (g x)) := by
  intro p hp
  have he (x : A) (hx : x ∈ T) (w : κ → ℂ) :
      eval (Sum.elim (f x) w) p = 0 := by
    let L := Sum.elim (fun i ↦ C (f x i)) (fun i : κ ↦ MvPolynomial.X i)
    have hu (z : κ → ℂ) : (fun i ↦ eval z (L i)) = Sum.elim (f x) z := by
      funext i
      cases i <;> simp [L]
    rw [← hu]
    apply (hf x hx).extend p L
    rintro y ⟨hy,he⟩
    rw [hu,← he]
    exact hp y hy
  apply MvPolynomial.funext
  intro z
  let L := Sum.elim (fun i : ι ↦ MvPolynomial.X i) (fun j ↦ C (z (Sum.inr j)))
  have hu (w : ι → ℂ) : (fun i ↦ eval w (L i)) = Sum.elim w (z ∘ Sum.inr) := by
    funext i
    cases i <;> simp [L]
  have hz := h.extend p L (fun x hx ↦ by rw [hu]; exact he _ hx _) (z ∘ Sum.inl)
  rw [hu,show Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z from by funext i; cases i <;> rfl] at hz
  exact hz

theorem Dominant.reindex (h : Dominant S f) (e : κ ≃ ι) :
    Dominant S (fun x ↦ f x ∘ e) := by
  intro p hp
  apply (renameEquiv ℂ e).injective
  rw [map_zero]
  exact h _ fun x hx ↦ by change eval (f x) (rename e p) = 0; rw [eval_rename]; exact hp x hx

end BMSZ.AC.Boundary

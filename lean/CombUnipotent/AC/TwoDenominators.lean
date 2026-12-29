import CombUnipotent.AC.CoordinateExtension
import CombUnipotent.AC.CoordinateInjective
import Mathlib.RingTheory.Noetherian.Basic

/-! # Extending a module embedding over the polynomial subring -/

noncomputable section
namespace BMSZ.AC.Saturation
open Module

variable {P N M ι : Type} [CommRing P] [AddCommGroup N] [Module P N]
  [AddCommGroup M] [Module P M]

/-- Two powers put every element into the copy of N. The exponent may vary. -/
def Clears (i : N →ₗ[P] M) (f g : P) : Prop :=
  ∀ x : M, ∃ (m : ℕ) (a b : N), i a = f^m • x ∧ i b = g^m • x

/-- Issue 297. No identity of the form af+bg=1 is required. -/
def Extension (P : Type) [CommRing P] : Prop :=
  ∀ (N M ι : Type) [AddCommGroup N] [Module P N] [AddCommGroup M] [Module P M]
    (i : N →ₗ[P] M) (j : N →ₗ[P] (ι → P)) (f g : P),
    Function.Injective i → f ≠ 0 → IsRelPrime f g → Clears i f g →
    ∃! F : M →ₗ[P] (ι → P), ∀ a, F (i a) = j a

variable [IsDomain P] [DecompositionMonoid P]

theorem extension (P : Type) [CommRing P] [IsDomain P] [DecompositionMonoid P] :
    Extension P := by
  intro N M ι _ _ _ _ i j f g hi hf hfg h
  have hval (x : M) : ∃ v : ι → P, ∃ (k : ℕ) (z : N), i z = f^k • x ∧ j z = f^k • v := by
    obtain ⟨m,a,b,ha,hb⟩ := h x
    obtain ⟨v,hv⟩ := extend_value i j hi hfg x m a b ha hb
    exact ⟨v,m,a,ha,hv⟩
  choose u hu using hval
  let F : M →ₗ[P] (ι → P) :=
    { toFun := u
      map_add' := fun x y ↦ unique_value i j hi hf _ _ _ (hu (x+y))
        (add_values i j f x y _ _ (hu x) (hu y))
      map_smul' := fun c x ↦ unique_value i j hi hf _ _ _ (hu (c • x))
        (scale_value i j f c x _ (hu x)) }
  refine ⟨F,fun a ↦ unique_value i j hi hf _ _ _ (hu (i a)) ⟨0,a,by simp,by simp⟩,?_⟩
  intro L hL
  apply LinearMap.ext
  intro x
  obtain ⟨m,a,_,ha,_⟩ := h x
  exact unique_value i j hi hf _ _ _ ⟨m,a,ha,by rw [← hL,ha,map_smul]⟩ (hu x)

theorem extend_embedding (i : N →ₗ[P] M) (j : N →ₗ[P] (ι → P)) {f g : P}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hf : f ≠ 0) (hfg : IsRelPrime f g) (h : Clears i f g)
    (hr : Function.Injective fun x : M ↦ f • x) :
    ∃ F : M →ₗ[P] (ι → P), (∀ a, F (i a) = j a) ∧ Function.Injective F := by
  obtain ⟨F,hF,_⟩ := extension P N M ι i j f g hi hf hfg h
  refine ⟨F,hF,injective_extension i j hj f hr ?_ F hF⟩
  intro x
  obtain ⟨m,a,_,ha,_⟩ := h x
  exact ⟨m,a,ha⟩

theorem compatible {L : Type} [AddCommGroup L] [Module P L]
    (i : N →ₗ[P] M) (k : N →ₗ[P] L) (j : N →ₗ[P] (ι → P)) {f g : P}
    (hi : Function.Injective i) (hf : f ≠ 0) (hfg : IsRelPrime f g) (h : Clears i f g)
    (F : M →ₗ[P] (ι → P)) (K : L →ₗ[P] (ι → P)) (u : M →ₗ[P] L)
    (hF : ∀ a, F (i a) = j a) (hK : ∀ a, K (k a) = j a) (hu : ∀ a, u (i a) = k a) :
    K.comp u = F := by
  apply (extension P N M ι i j f g hi hf hfg h).unique _ hF
  intro a
  rw [LinearMap.comp_apply,hu,hK]

/-- Each layer embeds over the same base. No finite generation of later
layers or surjectivity of the transition maps is assumed. -/
theorem stable [IsNoetherianRing P] [Finite ι]
    (D : ℕ → Type) [∀ n, AddCommGroup (D n)] [∀ n, Module P (D n)]
    (j : N →ₗ[P] (ι → P)) (hj : Function.Injective j)
    (i : ∀ n, N →ₗ[P] D n) (hi : ∀ n, Function.Injective (i n))
    (u : ∀ n, D n →ₗ[P] D (n+1)) (hu : ∀ n a, u n (i n a) = i (n+1) a)
    {f g : P} (hf : f ≠ 0) (hfg : IsRelPrime f g) (h : ∀ n, Clears (i n) f g)
    (hr : ∀ n, Function.Injective fun x : D n ↦ f • x) :
    ∃ r, ∀ n, r ≤ n → Function.Surjective (u n) := by
  choose F hF hI using fun n ↦ extend_embedding (i n) j (hi n) hj hf hfg (h n) (hr n)
  have eq (n : ℕ) (x : D n) : F (n+1) (u n x) = F n x :=
    LinearMap.congr_fun (compatible (i n) (i (n+1)) j (hi n) hf hfg (h n)
      (F n) (F (n+1)) (u n) (hF n) (hF (n+1)) (hu n)) x
  let R : ℕ →o Submodule P (ι → P) :=
    ⟨fun n ↦ LinearMap.range (F n),monotone_nat_of_le_succ (by
      rintro n _ ⟨x,rfl⟩
      exact ⟨u n x,eq n x⟩)⟩
  obtain ⟨r,hs⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance R
  refine ⟨r,fun n hn y ↦ ?_⟩
  have he : R n = R (n+1) := (hs n hn).symm.trans (hs _ (hn.trans (Nat.le_succ n)))
  have hy : F (n+1) y ∈ R n := by rw [he]; exact ⟨y,rfl⟩
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,hI (n+1) ((eq n x).trans hx)⟩

end BMSZ.AC.Saturation

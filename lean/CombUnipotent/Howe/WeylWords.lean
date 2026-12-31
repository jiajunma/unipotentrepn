import CombUnipotent.Howe.HomAction

/-!
# Word filtration on a representation of the canonical commutation relations

The representation can take values in any unital complex algebra.
Degree counts letters of the underlying symplectic space. The range
of the infinitesimal oscillator will lie in degree at most two.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

structure CCR (B : LinearMap.BilinForm ℂ E) (D : Type) [Ring D] [Algebra ℂ D] where
  gen : E →ₗ[ℂ] D
  relation : ∀ x y, gen x * gen y - gen y * gen x = B x y • (1 : D)

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

def piece (n : ℕ) : Submodule ℂ D := (1 ⊔ LinearMap.range a.gen) ^ n

def algebra : Subalgebra ℂ D := Algebra.adjoin ℂ (Set.range a.gen)

theorem constant (h : u ∈ a.piece 0) : ∃ c : ℂ, c • (1 : D) = u := by
  rw [piece,pow_zero,Submodule.mem_one] at h
  simpa only [Algebra.algebraMap_eq_smul_one] using h

theorem unit_mem (n : ℕ) : (1 : D) ∈ a.piece n := by
  have h : (1 : D) ∈ (1 ⊔ LinearMap.range a.gen : Submodule ℂ D) :=
    Submodule.mem_sup_left (Submodule.mem_one.mpr ⟨1,map_one _⟩)
  simpa only [piece,one_pow] using Submodule.pow_mem_pow _ h n

theorem letter (x : E) : a.gen x ∈ a.piece 1 := by
  rw [piece,pow_one]
  exact Submodule.mem_sup_right ⟨x,rfl⟩

theorem product (hu : u ∈ a.piece n) (hv : v ∈ a.piece m) : u*v ∈ a.piece (n+m) := by
  rw [piece,pow_add]
  exact Submodule.mul_mem_mul hu hv

theorem left (x : E) (hu : u ∈ a.piece n) : a.gen x*u ∈ a.piece (n+1) := by
  rw [Nat.add_comm]
  exact a.product (a.letter x) hu

theorem increasing : Monotone a.piece := by
  apply monotone_nat_of_le_succ
  intro k u hu
  simpa using a.product hu (a.unit_mem 1)

theorem step {P : D → Prop} (hu : u ∈ a.piece (n+1))
    (lower : ∀ x ∈ a.piece n, P x)
    (mul : ∀ y x, x ∈ a.piece n → P (a.gen y*x))
    (add : ∀ x y, P x → P y → P (x+y)) : P u := by
  rw [piece,pow_succ'] at hu
  refine Submodule.mul_induction_on hu ?_ add
  intro x hx y hy
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨s,rfl⟩ := Submodule.mem_one.mp hb
  obtain ⟨z,rfl⟩ := hc
  rw [add_mul,← Algebra.smul_def]
  exact add _ _ (lower _ (Submodule.smul_mem _ s hy)) (mul z _ hy)

theorem subalgebra (hu : u ∈ a.piece n) : u ∈ a.algebra := by
  induction n generalizing u with
  | zero =>
    obtain ⟨c,rfl⟩ := a.constant hu
    exact a.algebra.smul_mem (a.algebra.one_mem) c
  | succ n ih =>
    apply a.step hu (fun _ h ↦ ih h)
    · exact fun y x hx ↦ a.algebra.mul_mem (Algebra.subset_adjoin (Set.mem_range_self y)) (ih hx)
    exact fun _ _ ↦ a.algebra.add_mem

theorem finite_degree (hu : u ∈ a.algebra) : ∃ k : ℕ, u ∈ a.piece k := by
  refine Algebra.adjoin_induction (motive := fun x _ ↦ ∃ k : ℕ, x ∈ a.piece k) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨y,rfl⟩;exact ⟨1,a.letter y⟩
  · intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨0,Submodule.smul_mem _ _ (a.unit_mem 0)⟩
  · rintro x y _ _ ⟨k,hk⟩ ⟨j,hj⟩
    exact ⟨max k j,Submodule.add_mem _ (a.increasing (le_max_left _ _) hk)
      (a.increasing (le_max_right _ _) hj)⟩
  rintro x y _ _ ⟨k,hk⟩ ⟨j,hj⟩
  exact ⟨_,a.product hk hj⟩

end CCR
end BMSZ.Howe

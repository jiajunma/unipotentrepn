import CombUnipotent.Theory.SiegelPropagationStrings

/-! # Paired extremal vectors are detected by evaluation at one -/

noncomputable section

namespace BMSZ.Theory.SiegelPropagation
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}

theorem Word.upper (h : Word f g) (hu : Q.Jᴴ = Q.T) (hf : f ∈ Holomorphic Q)
    (hp : Upper false f) : Upper false g := by
  induction h with
  | start => exact hp
  | @next i j _ z hz ih =>
    intro k l hkl
    unfold A
    rw [← D.commute hu (hz.holomorphic hf) (root_skew _ _ _ _) (root_skew _ _ _ _)]
    have he := ih _ _ hkl
    unfold A at he
    rw [he,map_zero]

theorem Word.zero (h : Word f g) (hu : Q.Jᴴ = Q.T) (hf : f ∈ Holomorphic Q)
    (hp : Upper false f) (he : f 1 = 0) : g 1 = 0 := by
  cases h with
  | start => exact he
  | @next i j lt z hz =>
    change D Q true (Q.root j i) z 1 = 0
    rw [D.identity]
    exact congrFun (hz.upper hu hf hp i j lt) 1

theorem vanishes (hu : Q.Jᴴ = Q.T) (hf : f ∈ Holomorphic Q)
    (hp : Upper false f) (he : f 1 = 0) : Vanishes (strings f) 1 := by
  suffices strings f ≤ LinearMap.ker (LinearMap.proj 1 : Dual ℂ (H Q → ℂ))
    from fun _ h ↦ this h
  apply Submodule.span_le.mpr
  exact fun _ h ↦ Word.zero h hu hf hp he

def Bounded (f : H Q → ℂ) : Prop :=
  ∃ V : Submodule ℂ (H Q → ℂ), FiniteDimensional ℂ V ∧ Differential true V ∧ f ∈ V

theorem detects (hu : Q.Jᴴ = Q.T) (gen : Generated Q) (hf : f ∈ Holomorphic Q)
    (hb : Bounded f) (hp : Peak true μ f) (hl : Upper false f) (he : f 1 = 0) :
    f = 0 := by
  obtain ⟨U,hU,d,h⟩ := hb
  let _ : FiniteDimensional ℂ (strings f) := Submodule.finiteDimensional_of_le (within d h)
  have hz := propagate (hp.differential hu hf)
    (within (fun _ _ _ _ ↦ holomorphic _ _ _ _) hf) gen (vanishes hu hf hl he)
  exact (Submodule.mem_bot ℂ).mp (hz ▸ start f)

theorem Bounded.sub (hf : Bounded f) (hg : Bounded g) (c : ℂ) :
    Bounded (f - c • g) := by
  obtain ⟨U,hU,d,h⟩ := hf
  obtain ⟨W,hW,e,k⟩ := hg
  refine ⟨U ⊔ W,inferInstance,?_,
    (U ⊔ W).sub_mem (Submodule.mem_sup_left h) (Submodule.mem_sup_right (W.smul_mem c k))⟩
  intro X hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  exact Submodule.add_mem_sup (d X hx _ ha) (e X hx _ hb)


theorem Upper.sub (hf : Upper s f) (hg : Upper s g) (c : ℂ) :
    Upper s (f - c • g) := by
  intro i j hij
  rw [map_sub,map_smul,hf _ _ hij,hg _ _ hij,smul_zero,sub_zero]

theorem Peak.sub (hf : Peak s μ f) (hg : Peak s μ g) (c : ℂ) :
    Peak s μ (f - c • g) := by
  refine ⟨?_,hf.2.sub hg.2 c⟩
  intro i
  rw [map_sub,map_smul,hf.1,hg.1,smul_sub,smul_comm c]

theorem proportional (hu : Q.Jᴴ = Q.T) (gen : Generated Q)
    (hf : f ∈ Holomorphic Q) (hg : g ∈ Holomorphic Q)
    (hb : Bounded f) (hc : Bounded g) (hp : Peak true μ f) (hq : Peak true μ g)
    (hl : Upper false f) (hm : Upper false g) (hn : g ≠ 0) :
    f = (f 1 / g 1) • g := by
  have he : g 1 ≠ 0 := fun h ↦ hn (detects hu gen hg hc hq hm h)
  apply sub_eq_zero.mp
  apply detects hu gen ((Holomorphic Q).sub_mem hf ((Holomorphic Q).smul_mem _ hg))
    (hb.sub hc _) (hp.sub hq _) (hl.sub hm _)
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ he,sub_self]

end BMSZ.Theory.SiegelPropagation

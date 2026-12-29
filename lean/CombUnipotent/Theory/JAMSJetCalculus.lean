import CombUnipotent.Theory.JAMSJet

/-! # Scalar tests and linear images of finite curves -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem jet_map {V : Type} [AddCommGroup V] [Module ℂ V] {p : ℂ → V} {u : V} (hp : FiniteJet p u)
    {W : Type} [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W) :
    FiniteJet (fun t ↦ L (p t)) (L u) := by
  induction hp with
  | const v =>
      simpa only [map_zero] using FiniteJet.const (L v)
  | add hp hq ih ih' =>
      simpa only [map_add] using FiniteJet.add ih ih'
  | smul ha hp ih =>
      simpa only [map_add, map_smul] using FiniteJet.smul ha ih

theorem jet_sum {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} (s : Finset ι) (p : ι → ℂ → V)
    (u : ι → V) (h : ∀ i ∈ s, FiniteJet (p i) (u i)) :
    FiniteJet (fun t ↦ ∑ i ∈ s, p i t) (∑ i ∈ s, u i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simpa using (FiniteJet.const (0 : V))
  | insert a s ha ih =>
      intro h
      have hpa : FiniteJet (p a) (u a) :=
        h a (Finset.mem_insert_self a s)
      have hps : ∀ i ∈ s, FiniteJet (p i) (u i) := by
        intro i hi
        exact h i (Finset.mem_insert_of_mem hi)
      simpa [ha] using FiniteJet.add hpa (ih hps)

theorem jet_mul_left {A : Type} [Ring A] [Algebra ℂ A] {p : ℂ → A} {u : A} (hp : FiniteJet p u) (a
    : A) :
    FiniteJet (fun t ↦ a * p t) (a * u) := by
  induction hp with
  | const v =>
      simpa only [mul_zero] using (FiniteJet.const (a * v))
  | add hp hq ihp ihq =>
      simpa only [mul_add] using ihp.add ihq
  | smul ha hp ih =>
      simpa only [mul_smul_comm, mul_add] using (FiniteJet.smul ha ih)

theorem jet_mono {V : Type} [AddCommGroup V] [Module ℂ V] {p : ℂ → V} {u : V} {W : Type}
    [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W) (h : Function.Injective L) :
    ∃ Q : W →ₗ[ℂ] V, (∀ t, Q (L (p t)) = p t) ∧ Q (L u) = u := by
  obtain ⟨Q, hQ⟩ := LinearMap.exists_leftInverse_of_injective L (LinearMap.ker_eq_bot.mpr h)
  refine ⟨Q, ?_, ?_⟩
  · intro t
    simpa using DFunLike.congr_fun hQ (p t)
  · simpa using DFunLike.congr_fun hQ u

theorem jet_const_deriv {V : Type} [AddCommGroup V] [Module ℂ V] (v : V) (a : ℂ → ℂ) (b : ℂ) (ha :
    HasDerivAt a b 0) :
    FiniteJet (fun t ↦ a t • v) (b • v) := by
  simpa using FiniteJet.smul ha (FiniteJet.const v)

end BMSZ.Theory.Paper.JAMS.Family

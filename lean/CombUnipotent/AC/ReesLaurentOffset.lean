import CombUnipotent.AC.ReesLaurentLayers

/-! # Recovering each integer degree, including the zero tail
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular

variable {V X G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [Group G] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q} (M : HC s X)
    (J : Submodule ℂ (ℤ → X)) (b : ℤ)
    (ht : ∀ z ∈ J, (fun i : ℤ ↦ z (i-1)) ∈ J)
    (hb : ∀ z ∈ J, ∀ i ≤ b, z i = 0)
    (hd : ∀ a : Q.g, ∀ z ∈ J, (fun i : ℤ ↦ M.D a (z (i-1))) ∈ J)

theorem laurent_offset (i : ℤ) :
    (laurentLayers M J b ht hb hd).space (i-b).toNat = laurentSpace J i := by
  change laurentSpace J ((↑(i-b).toNat : ℤ)+b) = _
  by_cases h : b ≤ i
  · rw [show ((↑(i-b).toNat : ℤ)+b) = i by omega]
  · rw [show ((↑(i-b).toNat : ℤ)+b) = b by omega, laurent_start J b hb,
      laurent_start J i (fun z hz n hn ↦ hb z hz n (by omega))]

theorem laurent_exhaust (hex : ∀ x : X, ∃ i : ℤ, x ∈ laurentSpace J i) :
    ∀ x, ∃ n, x ∈ (laurentLayers M J b ht hb hd).space n := by
  intro x
  obtain ⟨i,hi⟩ := hex x
  exact ⟨(i-b).toNat,by rwa [laurent_offset]⟩

theorem laurent_stable (hk : ∀ g, ∀ z ∈ J, (fun i : ℤ ↦ M.K g (z i)) ∈ J) :
    ∀ g n x, x ∈ (laurentLayers M J b ht hb hd).space n →
      M.K g x ∈ (laurentLayers M J b ht hb hd).space n :=
  fun g n x hx ↦ laurent_compact J (M.K g) (hk g) (n+b) x hx

end BMSZ.AC.Rees

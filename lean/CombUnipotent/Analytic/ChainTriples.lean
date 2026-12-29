import CombUnipotent.Analytic.Basic
import CombUnipotent.CountingProof.NeutralSimilarity

/-! # From commutator triples to the operators of the neutral comparison -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

theorem chain_operator_triple_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {h e f : Module.End ℂ
    V} :
    Triple h e f ↔ ∃ a : Neutral.Triple V, a.H = h ∧ a.E = e ∧ a.F = f := by
  constructor
  · intro ht
    rcases ht with ht | ⟨rfl, rfl, rfl⟩
    · exact ⟨Neutral.ofTriple ht, rfl, rfl, rfl⟩
    · exact ⟨{ H := 0, E := 0, F := 0, ef := by simp, he := by simp, hf := by simp }, rfl, rfl, rfl⟩
  · rintro ⟨a, rfl, rfl, rfl⟩
    exact Neutral.triple_or_trivial a

theorem chain_raising_nilpotent {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {h e f : Module.End ℂ V} (t : Triple h e f) :
    IsNilpotent e := by
  rcases t with ht | ⟨rfl, rfl, rfl⟩
  · exact Neutral.raising_nilpotent (Neutral.ofTriple ht)
  · exact ⟨1, by simp⟩

theorem chain_lowering_nilpotent {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {h e f : Module.End ℂ V} (t : Triple h e f) :
    IsNilpotent f := by
  rcases t with ht | ⟨hh, he, hf⟩
  · exact Neutral.lowering_nilpotent (Neutral.ofTriple ht)
  · rw [hf]
    exact ⟨1, by simp⟩

theorem chain_zero_raising {V : Type*} [AddCommGroup V] [Module ℂ V] {h e f : Module.End ℂ V} (t :
    Triple h e f) (hz : e = 0) :
    h = 0 ∧ f = 0 := by
  rcases t with t | ⟨hh, _, hf⟩
  · exfalso
    apply t.h_ne_zero
    rw [← t.lie_e_f, hz, zero_lie]
  · exact ⟨hh, hf⟩

theorem chain_power_weights {V : Type*} [AddCommGroup V] [Module ℂ V] {h e f : Module.End ℂ V} (t
    : Triple h e f) (r : ℕ) (x : V) :
    h ((e ^ r) x) - (e ^ r) (h x) = ((r : ℂ) * 2) • (e ^ r) x := by
  exact Neutral.commute_power h e 2 (by
    intro y
    rcases t with ht | ⟨rfl, rfl, rfl⟩
    · exact (Neutral.ofTriple ht).he y
    · simp) r x

theorem chain_neutral_comparison {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {h e f : Module.End ℂ V} {p
    u v : Module.End ℂ W} (r : Triple h e f) (s : Triple p u v) (hr : ∀ i, powerRank e i =
    powerRank u i) :
    ∃ A : V ≃ₗ[ℂ] W, (∀ x, u (A x) = A (e x)) ∧ ∀ x, p (A x) = A (h x) := by
  have hA : ∃ A : Neutral.Triple V, A.H = h ∧ A.E = e := by
    rcases r with r | ⟨hh, he', hf⟩
    · exact ⟨Neutral.ofTriple r, rfl, rfl⟩
    · let A : Neutral.Triple V :=
        { H := 0
          E := 0
          F := 0
          ef := by intro x; simp
          he := by intro x; simp
          hf := by intro x; simp }
      exact ⟨A, hh.symm, he'.symm⟩
  have hB : ∃ B : Neutral.Triple W, B.H = p ∧ B.E = u := by
    rcases s with s | ⟨hh, he', hf⟩
    · exact ⟨Neutral.ofTriple s, rfl, rfl⟩
    · let B : Neutral.Triple W :=
        { H := 0
          E := 0
          F := 0
          ef := by intro x; simp
          he := by intro x; simp
          hf := by intro x; simp }
      exact ⟨B, hh.symm, he'.symm⟩
  obtain ⟨A, hAH, hAE⟩ := hA
  obtain ⟨B, hBH, hBE⟩ := hB
  have hr' : ∀ k, powerRank A.E k = powerRank B.E k := by
    intro k
    rw [hAE, hBE]
    exact hr k
  obtain ⟨U, hE, hH⟩ := Neutral.neutral_of_ranks A B hr'
  refine ⟨U, ?_, ?_⟩
  · intro x
    simpa only [hBE, hAE] using hE x
  · intro x
    simpa only [hBH, hAH] using hH x

theorem chain_conjugate_triple {V : Type*} [AddCommGroup V] [Module ℂ V] {h e f : Module.End ℂ V}
    {W : Type*} [AddCommGroup W] [Module ℂ W] (a : V ≃ₗ[ℂ] W) (t : Triple h e f) :
    Triple (a.conj h) (a.conj e) (a.conj f) := by
  change Triple (a.lieConj h) (a.lieConj e) (a.lieConj f)
  rcases t with t | ⟨rfl, rfl, rfl⟩
  · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
    · intro hz
      exact t.h_ne_zero (a.lieConj.injective (hz.trans (map_zero a.lieConj).symm))
    · rw [← a.lieConj.map_lie, t.lie_e_f]
    · rw [← a.lieConj.map_lie, t.lie_h_e_nsmul, map_nsmul]
    · rw [← a.lieConj.map_lie, t.lie_h_f_nsmul]
      simp only [map_neg, map_nsmul]
  · exact Or.inr ⟨map_zero a.lieConj, map_zero a.lieConj, map_zero a.lieConj⟩

end BMSZ.Counting.Analytic

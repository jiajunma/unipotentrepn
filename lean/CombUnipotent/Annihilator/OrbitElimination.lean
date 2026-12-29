import CombUnipotent.Annihilator.Characters

/-!
# Eliminating lower weight orbits in virtual characters

A finite sum indexed by `Fin n` presents any member of the span.
A decreasing natural rank on the strictly lower orbits then suffices
to isolate a leading orbit of multiplicity one.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Tensors

open Wall Module
open scoped Classical

private theorem finSum_of_mem_span_range {I V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : I → V) {x : V} (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    ∃ (n : ℕ) (F : Fin n → I) (a : Fin n → ℂ), ∑ i, a i • v (F i) = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨1, fun _ => i, fun _ => 1, by simp⟩
  | zero =>
      exact ⟨0, Fin.elim0, fun _ => 0, by simp⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨m, F, a, ha⟩ := ihx
      obtain ⟨n, G, b, hb⟩ := ihy
      refine ⟨m + n, Fin.addCases F G, Fin.addCases a b, ?_⟩
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, ha, hb]
  | smul c x _ ih =>
      obtain ⟨n, F, a, ha⟩ := ih
      refine ⟨n, F, fun i => c * a i, ?_⟩
      rw [← ha, Finset.smul_sum]
      simp only [mul_smul]

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}

theorem orbitCharacters_of_triangular (T : Tensors Q) (height : Q.Q → ℕ)
    (o : Q.Q → Finset Q.Q)
    (ho : ∀ δ β, β ∈ o δ ↔ ∃ w : R.weyl, Q.linear w δ = β)
    (h : ∀ δ, ∃ f : T.F, ∃ s : Finset Q.Q, ∃ c : Q.Q → ℂ,
      (∀ β ∈ s, height β < height δ) ∧
      weightSum (T.weights f) = (∑ γ ∈ o δ, irrBasis Q.Q γ) +
        ∑ β ∈ s, c β • ∑ γ ∈ o β, irrBasis Q.Q γ) :
    OrbitCharacters T := by
  let v := fun f : T.F => weightSum (T.weights f)
  let S := Submodule.span ℂ (Set.range v)
  let orb := fun δ : Q.Q => ∑ γ ∈ o δ, irrBasis Q.Q γ
  have hmem : ∀ n : ℕ, ∀ δ : Q.Q, height δ = n → orb δ ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro δ hδ
        obtain ⟨f, s, c, hlt, heq⟩ := h δ
        have hf : v f ∈ S := Submodule.subset_span (Set.mem_range_self f)
        have hs : (∑ β ∈ s, c β • orb β) ∈ S := by
          apply S.sum_mem
          intro β hβ
          exact S.smul_mem (c β) (ih (height β) (hδ ▸ hlt β hβ) β rfl)
        change v f = orb δ + ∑ β ∈ s, c β • orb β at heq
        rw [heq] at hf
        simpa only [add_sub_cancel_right] using S.sub_mem hf hs
  intro δ
  obtain ⟨n, F, a, ha⟩ := finSum_of_mem_span_range v (hmem (height δ) δ rfl)
  refine ⟨n, F, a, ?_⟩
  intro s hs
  have heq : s = o δ := Finset.ext fun β => (hs β).trans (ho δ β).symm
  rw [heq]
  exact ha

end BMSZ.Counting.Continuation.AV.Tensors

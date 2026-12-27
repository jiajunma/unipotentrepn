import CombUnipotent.Cartans.RealParameterTranslation

/-! # A common regular weight and the restriction isomorphism of Lemma 4.4 -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {L M V I : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup V] [Module ℂ V]

theorem avoid (f : I → M →+ ℂ) (z : I → ℂ) (hf : ∀ i, ∃ y, f i y ≠ 0)
    (S : Finset I) : ∃ x : M, ∀ i ∈ S, z i + f i x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := hf i
    let bad (j : I) := {n : ℕ | z j + f j (x + n • y) = 0}
    have hbad (j : I) (hj : j ∈ (↑(insert i S) : Set I)) : (bad j).Finite := by
      apply Set.Subsingleton.finite
      intro n hn m hm
      change z j + f j (x + n • y) = 0 at hn
      change z j + f j (x + m • y) = 0 at hm
      rw [map_add, map_nsmul, nsmul_eq_mul] at hn hm
      have hne : f j y ≠ 0 := by
        intro he
        obtain h|h := Finset.mem_insert.mp hj
        · exact hy (h ▸ he)
        · rw [he, mul_zero, add_zero] at hn
          exact hx j h hn
      exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hne
        (add_left_cancel (add_left_cancel (hn.trans hm.symm))))
    obtain ⟨n,hn⟩ := ((insert i S).finite_toSet.biUnion hbad).exists_notMem
    exact ⟨x + n • y, fun j hj he ↦ hn (Set.mem_iUnion₂.mpr ⟨j,hj,he⟩)⟩

variable [Finite I] (a : L) (j : M →+ L) (coroot : I → L →+ ℂ) (offset : I → ℂ)

def Regular (x : L) := ∀ i, offset i + coroot i x ≠ 0

/-- The condition on the roots is the root-coroot identity. -/
theorem regular_exists (root : I → M) (hp : ∀ i, coroot i (j (root i)) = 2) :
    ∃ μ, Regular coroot offset (a + j μ) := by
  let _ := Fintype.ofFinite I
  obtain ⟨x,hx⟩ := avoid (fun i ↦ (coroot i).comp j) (fun i ↦ offset i + coroot i a)
    (fun i ↦ ⟨root i, by rw [AddMonoidHom.comp_apply, hp]; norm_num⟩) Finset.univ
  refine ⟨x, fun i ↦ ?_⟩
  simpa only [map_add, AddMonoidHom.comp_apply, add_assoc] using hx i (Finset.mem_univ i)

namespace System.Inclusion

variable {a j} {P : System L V} {Q : System M V} (D : P.Inclusion Q a j)

/-- The regular part of Theorem 4.1, applied to the two coherent family spaces,
suffices for the linear isomorphism in Lemma 4.4. -/
theorem lemma_4_4 (root : I → M) (hp : ∀ i, coroot i (j (root i)) = 2)
    (hP : ∀ x, Regular coroot offset x → Function.Bijective (P.evaluation x))
    (hQ : ∀ x, Regular coroot offset (a + j x) → Function.Bijective (Q.evaluation x)) :
    Function.Bijective (map D.compatible) := by
  obtain ⟨μ,hμ⟩ := regular_exists a j coroot offset root hp
  exact D.isomorphism μ (hP _ hμ) (hQ _ hμ)

end System.Inclusion

end BMSZ.Counting.RealTorus.Coherent

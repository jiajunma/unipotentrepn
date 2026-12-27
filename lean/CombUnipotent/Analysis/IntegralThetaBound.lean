import CombUnipotent.Analysis.IntegralThetaImage

/-! # Boundedness through the two moment maps (Lemma 8.5) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module TensorProduct
open scoped Classical TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] {G H : Type*}
  {A M N : Type*} [AddCommGroup A] [Module R A] [Module S A] [SMulCommClass R S A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- The ideal containment on the joint coordinate ring, allowing
different rings of scalars on the two sides. -/
def Transport (A : Type*) [AddCommGroup A] [Module R A] [Module S A]
    (I : Ideal R) (J : Ideal S) (l : ℕ) : Prop :=
  ∀ s ∈ J ^ l, ∀ x : A, s • x ∈ multiple A I

section
variable {A' : Type*} [CommRing A'] [Algebra R A'] [Algebra S A']
  {I : Ideal R} {J : Ideal S}

/-- The radical inclusion given by the moment-map inclusion suffices.
Only the pulled back ideal needs to be finitely generated. -/
theorem Transport.of_radical
    (h : J.map (algebraMap S A') ≤ (I.map (algebraMap R A')).radical)
    (hf : (J.map (algebraMap S A')).FG) :
    ∃ l, Transport A' I J l := by
  obtain ⟨l,hl⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h hf
  rw [← Ideal.map_pow] at hl
  refine ⟨l,fun s hs x ↦ ?_⟩
  rw [multiple,Ideal.smul_top_eq_map,Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (hl (Ideal.mem_map_of_mem _ hs))

end

namespace Image

variable (p : A ⊗[R] M →ₗ[S] N) {I : Ideal R} {J : Ideal S} {l : ℕ}

theorem advance (h : Transport A I J l) (n : ℕ) :
    (J ^ l) • part p I n ≤ part p I (n+1) := by
  refine Submodule.smul_le.mpr ?_
  rintro s hs _ ⟨z,rfl⟩
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,smul_add]; exact Submodule.add_mem _ hx hy
  | tmul x y =>
    rw [restrict_tmul,← map_smul,smul_tmul']
    refine Submodule.smul_induction_on (p := fun x ↦ p (x ⊗ₜ[R] y.val) ∈ part p I (n+1))
      (h s hs x) ?_ ?_
    · intro r hr a _
      rw [TensorProduct.smul_tmul]
      apply mem
      rw [power_succ]
      exact Submodule.smul_mem_smul hr y.prop
    · intro x y hx hy
      rw [add_tmul,map_add]
      exact Submodule.add_mem _ hx hy

theorem power_le_part (h : Transport A I J l) (ho : Function.Surjective p) (n : ℕ) :
    power N J (l*n) ≤ part p I n := by
  induction n with
  | zero => rw [start p I ho]; exact le_top
  | succ n ih =>
    rw [Nat.mul_succ,add_comm,power,pow_add,Submodule.mul_smul]
    apply le_trans _ (advance p h n)
    exact Submodule.smul_le.mpr fun _ hs _ hx ↦ Submodule.smul_mem_smul hs (ih hx)

theorem bounded (h : Transport A I J l) (ho : Function.Surjective p) {n : ℕ}
    (hn : power M I n = ⊥) : power N J (l*n) = ⊥ := by
  apply eq_bot_iff.mpr
  exact (power_le_part p h ho n).trans (finish p I n hn).le

end Image

end BMSZ.Analysis.SectionTen.Moment

import CombUnipotent.Cartans.RealMatrixPacketAlternants
import CombUnipotent.Cartans.RealParameterExtremal

/-! # The regular Cartan character formula implies the standard representation formula -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V U : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (T : OrbitTable G)

open Continuation.Wall (Chart)
open RealTorus.Coherent (Coset)
variable {L J : Type} [AddCommGroup L] {A : Coset G L}
  {ρ : Representation ℂ G V}

/-- The regular Cartan character formula at μ and at each of its
simple-reflection translates, after fixing the imaginary orientations.
No evaluation on a lower stratum is prescribed. -/
structure Restrictions (M : T.Chambers) (P : Chart A ρ) (s : J → G) where
  U : Type
  [add : AddCommGroup U]
  [mod : Module ℂ U]
  formula : T.Numerator M U
  μ : L
  b : Basis T.Space ℂ V
  height : T.C → ℕ
  observe : ℕ → P.U →ₗ[ℂ] U
  vanishes (x : T.Space) (g : G) (n : ℕ) : g ∈ insert 1 (Set.range s) →
    height x.1 < n → observe n (P.value (A.act g⁻¹ μ) (b x)) = 0
  leading (x : T.Space) (g : G) : g ∈ insert 1 (Set.range s) →
    observe (height x.1) (P.value (A.act g⁻¹ μ) (b x)) =
      formula.alternating x.1 (T.incl g * (show T.ambient from x.2.out))

attribute [instance] Restrictions.add Restrictions.mod

namespace Restrictions

variable {T} {M : T.Chambers} {P : Chart A ρ} {s : J → G} (D : T.Restrictions M P s)

def test (n : ℕ) := D.observe n ∘ₗ P.value D.μ

theorem lower (x : T.Space) (n : ℕ) (h : D.height x.1 < n) : D.test n (D.b x) = 0 := by
  have he := D.vanishes x 1 n (Set.mem_insert _ _) h
  rw [inv_one,A.one] at he
  exact he

theorem equal (x : T.Space) : D.test (D.height x.1) (D.b x) = D.formula.value x := by
  have he := D.leading x 1 (Set.mem_insert _ _)
  rw [inv_one,A.one,map_one,one_mul] at he
  exact he

theorem step (g : G) (hg : g ∈ Set.range s) : T.IntegralStep ρ D.b D.height g := by
  intro x
  apply below_from_restrictions D.b (fun i ↦ D.height i.1) D.test D.formula.value
    D.formula.linearIndependent D.lower D.equal
  intro n hn
  rw [map_sub,map_smul,test,LinearMap.comp_apply,P.action]
  rcases hn.eq_or_lt with he | hl
  · subst n
    rw [D.leading x g (Set.mem_insert_of_mem _ hg),D.formula.translated]
    exact sub_eq_zero.mpr (congrArg (T.scalar (T.incl g) x • ·) (D.equal _).symm)
  · rw [D.vanishes x g n (Set.mem_insert_of_mem _ hg) hl]
    exact sub_eq_zero.mpr (by
      change 0 = _ • D.test n _
      rw [D.lower (T.shift (T.incl g) x) _ hl,smul_zero])

include D in
theorem standard (h : Subgroup.closure (Set.range s) = ⊤) : T.Standard ρ :=
  T.integral_character ρ D.b D.height h D.step

end Restrictions

end BMSZ.Counting.Cartans.OrbitTable

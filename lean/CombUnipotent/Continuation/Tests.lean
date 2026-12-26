import CombUnipotent.Continuation.Vogan
import CombUnipotent.CellSum.Main

/-! # Transport and comparison of stabilizer multiplicities -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

/-- A stabilizer representation specified by restriction along φ. -/
structure Test where
  K : Type
  W : Type
  [subgroup : Group K]
  [group : Group W]
  [finite : Finite K]
  φ : K →* W
  rep : FDRep ℂ W

attribute [instance] Test.subgroup Test.group Test.finite

namespace Test
variable (P Q : Test)

abbrev action := realize P.rep

def mult := inducedMultiplicity P.φ 1 P.action

def prod : Test where
  K := P.K × Q.K
  W := P.W × Q.W
  φ := P.φ.prodMap Q.φ
  rep := FDRep.of (outer P.action Q.action)

theorem mult_prod : (P.prod Q).mult = P.mult * Q.mult := by
  have he := outer_mult P.action Q.action P.φ Q.φ 1 1
  rw [pairChar_one] at he
  exact he

def SameTrace : Prop :=
  ∃ e : P.K ≃ Q.K, ∀ k, P.action.character (P.φ k) = Q.action.character (Q.φ (e k))

theorem SameTrace.eq {P Q : Test} (h : SameTrace P Q) : P.mult = Q.mult := by
  obtain ⟨e,he⟩ := h
  apply Nat.cast_injective (R := ℂ)
  rw [mult,mult,mean_mult,mean_mult]
  exact mean_equiv e (fun k ↦ by simp [he])

/-- Restriction of a simple constituent embeds into restriction of
the entire ordered pair before diagonal splitting. -/
def Embeds : Prop :=
  ∃ (e : P.K ≃* Q.K)
    (f : IntertwiningMap (P.action.comp P.φ) (Q.action.comp (Q.φ.comp e.toMonoidHom))),
    Function.Injective f

theorem rank_eq : P.mult =
    finrank ℂ ((characterLine (1 : P.K →* ℂ)).IntertwiningMap (P.action.comp P.φ)) := by
  rw [mult,inducedMultiplicity_eq, (characterEquiv _ _).finrank_eq]

theorem Embeds.le {P Q : Test} (h : Embeds P Q) : P.mult ≤ Q.mult := by
  obtain ⟨e,f,hi⟩ := h
  let R : Test := {K := P.K, W := Q.W, φ := Q.φ.comp e.toMonoidHom, rep := Q.rep}
  have he : SameTrace R Q := ⟨e.toEquiv,fun k ↦ rfl⟩
  rw [← he.eq,rank_eq,rank_eq]
  exact LinearMap.finrank_le_finrank_of_injective (post_inj (MonoidHom.id P.K)
    (characterLine 1) f hi)

end Test

end BMSZ.Counting.Continuation

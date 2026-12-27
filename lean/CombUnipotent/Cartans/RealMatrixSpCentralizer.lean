import CombUnipotent.Cartans.RealMatrixSpToral

/-! # Every block model gives a full-rank Cartan and occurs in each space of its signature -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

open RealTorus
namespace Chart
variable [Fintype A] (B : Chart t s r A)

local notation "F" => evenData t s r A

theorem centralizer_iff (g : Vec (LinesOf t s r A) ≃ₗ[ℂ] Vec (LinesOf t s r A)) :
    g ∈ centralizer B.space (Set.range B.family.op) ↔
      ∃ z : RealTorus.Diagonal t s r A, ∀ x, g x = scales z.val x := by
  constructor
  · rintro ⟨hg,_,hc⟩
    obtain ⟨R,⟨u,hu⟩,_⟩ :=
      (F).family.generic_centralizer (F).injective (even_rank t s r A).le
    have he : ((F).op u).charpoly.Separable := by
      change (F).op u = R.op at hu
      rw [hu]
      exact R.simple
    have hs : separates {(F).value u} := fun _ _ hn ↦ ⟨_,rfl,((F).distinct he).ne hn⟩
    apply B.central hg hs
    rintro _ (rfl : _ = (F).value u) x
    exact DFunLike.congr_fun (hc _ ⟨u,rfl⟩).eq.symm x
  · rintro ⟨z,hg⟩
    obtain ⟨f,hf,hd,he⟩ := B.realize z
    have : g = f := LinearEquiv.ext fun x ↦ (hg x).trans (he x).symm
    subst g
    refine ⟨hf,hd,?_⟩
    rintro _ ⟨u,rfl⟩
    apply LinearMap.ext
    intro x
    change scales ((F).value u) (f x) = f (scales ((F).value u) x)
    rw [he,he]
    funext i
    exact mul_right_comm _ _ _

variable (P : Isometry C B.space)

def pullGroup := centralizer C (Set.range (P.pull B.family).op)

theorem pull_iff (g : V ≃ₗ[ℂ] V) :
    g ∈ B.pullGroup P ↔
    ∃ z : RealTorus.Diagonal t s r A, ∀ x, P.transfer g x = scales z.val x :=
  (P.centralizer_iff B.family g).trans (B.centralizer_iff _)

def pullPosition (he : C.ε = B.ε) (hd : C.d = B.d) : Standard.Position C (B.pullGroup P) B where
  he := he
  hd := hd
  P := P
  forward g hg := by
    obtain ⟨z,hz⟩ := (B.pull_iff P g).mp hg
    exact ⟨z,fun x ↦ (P.transfer_map _ _).symm.trans (hz _)⟩
  back z := by
    obtain ⟨f,_,_,he⟩ := B.realize z
    let g := P.symm.transfer f
    have ht : P.transfer g = f := P.symm.transfer_back _
    refine ⟨g,(B.pull_iff P _).mpr ⟨z,by rw [ht]; exact he⟩,fun x ↦ ?_⟩
    rw [← P.transfer_map,ht,he]

theorem pull_cartan [FiniteDimensional ℂ V] : IsCartan C (B.pullGroup P) := by
  refine .fromLie (P.pull B.family) (P.pull_injective (F).injective) ?_
  rw [P.map.finrank_eq]
  exact (even_rank t s r A).le

end Chart

end BMSZ.Counting.RealMatrix.Standard

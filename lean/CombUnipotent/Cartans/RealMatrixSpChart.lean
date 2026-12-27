import CombUnipotent.Cartans.RealMatrixSpDiagonal

/-! # Charts of actual real Cartan subgroups -/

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

/-- The signs and the two restrictions on the sizes of the blocks. -/
structure Chart (t s r : ℕ) (A : Type) extends Signs where
  single : d = -1 → r = 0
  split : A → ε*d = 1

namespace Chart

def realSympl (t k : ℕ) (A : Type) : Chart t k 0 A :=
  ⟨Signs.sp,fun _ ↦ rfl,fun _ ↦ by norm_num [Signs.sp]⟩

def quatSympl (t s r : ℕ) : Chart t s r (Fin 0) :=
  ⟨Signs.qsp,by norm_num [Signs.qsp],Fin.elim0⟩

def quatOrth (t k : ℕ) : Chart t k 0 (Fin 0) :=
  ⟨Signs.qso,fun _ ↦ rfl,Fin.elim0⟩

variable (B : Chart t s r A)

abbrev data := B.toSigns.model t s r A B.split

variable [Fintype A]

abbrev space := B.data.space

theorem real_iff {f : Vec (LinesOf t s r A) ≃ₗ[ℂ] Vec (LinesOf t s r A)}
    {z : Vec (LinesOf t s r A)} (hz : ∀ x, f x = scales z x) :
    f ∈ B.space.realGroup ↔ Torus z := B.data.diagonal_iff f hz

theorem realize (z : RealTorus.Diagonal t s r A) :
    ∃ f ∈ B.space.realGroup, LinearMap.det f.toLinearMap = 1 ∧ ∀ x, f x = scales z.val x := by
  obtain ⟨f,_,hd,hf⟩ := (maximal_even t s r A).1 z.val z.property
  exact ⟨f,(B.real_iff hf).mpr z.property,hd,hf⟩

theorem central {f : Vec (LinesOf t s r A) ≃ₗ[ℂ] Vec (LinesOf t s r A)}
    (hf : f ∈ B.space.realGroup)
    {S : Set (Vec (LinesOf t s r A))} (hs : separates S) (hc : centralizes f S) :
    ∃ z : RealTorus.Diagonal t s r A, ∀ x, f x = scales z.val x := by
  obtain ⟨z,hz⟩ := Change.diagonal _ hs hc
  have he := scale_of_diagonal _ hz
  exact ⟨⟨z,(B.real_iff he).mp hf⟩,he⟩
end Chart

structure Position (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V))
    {t s r : ℕ} {A : Type} [Fintype A] (B : Chart t s r A) where
  he : C.ε = B.ε
  hd : C.d = B.d
  P : Isometry C B.space
  forward : ∀ g ∈ H, ∃ z : RealTorus.Diagonal t s r A, ∀ x, P.map (g x) = scales z.val (P.map x)
  back : ∀ z : RealTorus.Diagonal t s r A, ∃ g ∈ H, ∀ x, P.map (g x) = scales z.val (P.map x)

end BMSZ.Counting.RealMatrix.Standard

import CombUnipotent.Orbit.RealClasses
import CombUnipotent.Unitary.GradedMatch

/-! # Graded conjugacy of odd nilpotents is classified by the signed diagram -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

open Jordan
variable {C : Sides V} {D : Sides W} {n m : ℕ} {b : Bool} {P : Submodule ℂ V}

def Related (C : Sides V) (D : Sides W) (T : Module.End ℂ V)
    (N : Module.End ℂ W) : Prop :=
  ∃ f : V ≃ₗ[ℂ] W, (∀ x, N (f x) = f (T x)) ∧ ∀ b x, D.p b (f x) = f (C.p b x)

theorem Related.ranks_eq (h : Related C D T N) : ranks C T = ranks D N := by
  obtain ⟨f,hf,hg⟩ := h
  funext i
  have he (b : Bool) : (image C T i b).map f.toLinearMap = image D N i b := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨f y,by rw [comp_apply,hg,comp_apply]; exact
        HalfFlag.intertwine_pow (f := f.toLinearMap) hf i _⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := f.surjective y
      exact ⟨_,⟨z,rfl⟩,by rw [comp_apply,comp_apply,hg]; exact
        (HalfFlag.intertwine_pow (f := f.toLinearMap) hf i _).symm⟩
  rw [ranks,ranks,← he,← he,f.finrank_map_eq,f.finrank_map_eq]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem extend (h : Reverses C T) (k : Reverses D N) (A : Match T N)
    (ht : T^m = 0) (hn : N^m = 0)
    (he : ∀ i b (x : A.H i), ∃ y, C.p b x = y.val ∧ D.p b (A.e i x) = (A.e i y).val) :
    Related C D T N := by
  obtain ⟨f,hf,hh⟩ := A.extend ht hn
  let P : Submodule ℂ V := {
    carrier := {x | ∀ b, D.p b (f x) = f (C.p b x)}
    zero_mem' := by intro b; simp
    add_mem' := fun hx hy b ↦ by rw [map_add,map_add,map_add,map_add,hx b,hy b]
    smul_mem' := fun a _ hx b ↦ by simp [map_smul,hx b] }
  have hp : P = ⊤ := by
    apply spans A.left ht
    · intro x hx b
      rw [← hf,show D.p b (N (f x)) = N (D.p (!b) (f x)) by simpa using k (!b) (f x),
        hx (!b),hf,show C.p b (T x) = T (C.p (!b) x) by simpa using h (!b) x]
    · intro i _ x hx b
      obtain ⟨y,hy,hb⟩ := he i b ⟨x,hx⟩
      change D.p b (f (⟨x,hx⟩ : A.H i)) = f (C.p b (⟨x,hx⟩ : A.H i))
      rw [hh,hy,hb,hh]
  exact ⟨f,hf,fun b x ↦ (show x ∈ P by rw [hp]; trivial) b⟩

theorem Label.related (h : Label C T F) (k : Label D N F) : Related C D T N := by
  choose H p using fun i b ↦ exists_part C T i b
  choose K q using fun i b ↦ exists_part D N i b
  have hd (i : ℕ) (b : Bool) : finrank ℂ (H i b) = finrank ℂ (K i b) := by
    have he := (multiplicities h (p i)).trans (multiplicities k (q i)).symm
    cases b
    · exact congrArg Prod.snd he
    · exact congrArg Prod.fst he
  let e (i : ℕ) (b : Bool) := LinearEquiv.ofFinrankEq _ _ (hd i b)
  let A : Match T N := {
    H i := H i true ⊔ H i false
    K i := K i true ⊔ K i false
    left i := assemble h.odd (p i)
    right i := assemble k.odd (q i)
    e i := matchPair (p i) (q i) (e i) }
  exact extend h.odd k.odd A h.shape.kill k.shape.kill
    (fun i ↦ matchPair_grade (p i) (q i) (e i))

theorem classified (h : Label C T F) (k : Label D N E) (hc : F.cols = E.cols) :
    Related C D T N ↔ F = E :=
  ⟨fun r ↦ h.unique k hc r.ranks_eq,by rintro rfl; exact h.related k⟩

end BMSZ.TypeA.Induction.Graded

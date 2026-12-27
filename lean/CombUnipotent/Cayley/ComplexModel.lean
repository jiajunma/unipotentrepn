import CombUnipotent.Cayley.ComplexUnique

/-! # Realizing every skew nilpotent without a prescribed real signature -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace JM
open Analysis
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {ρ π : Sl →ₗ⁅ℂ⁆ Module.End ℂ V} {xs : DualPart}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}
  {σ : Sl →ₗ⁅ℂ⁆ Module.End ℂ W} {f : V ≃ₗ[ℂ] W}

open SYD

def transfer (f : V ≃ₗ[ℂ] W) (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Sl →ₗ⁅ℂ⁆ Module.End ℂ W where
  toFun a := f.conj (ρ a)
  map_add' a b := by rw [map_add,map_add]
  map_smul' c a := by rw [map_smul,map_smul]; rfl
  map_lie' {a b} := by
    change f.conj (ρ ⁅a,b⁆) = ⁅f.conj (ρ a),f.conj (ρ b)⁆
    rw [ρ.map_lie,Ring.lie_def,Ring.lie_def]
    rw [map_sub]
    exact congrArg₂ (·-·) (map_mul (f.conjAlgEquiv ℂ) (ρ a) (ρ b))
      (map_mul (f.conjAlgEquiv ℂ) (ρ b) (ρ a))

theorem transfer_skew (h : Skew C ρ) (hf : ∀ x y, D.B (f x) (f y) = C.B x y) :
    Skew D (transfer f ρ) :=
  fun a ↦ skew_transport (h a) hf

theorem transfer_action (f : V ≃ₗ[ℂ] W) (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Respects ρ (transfer f ρ) f := by
  intro a x
  change f.conj (ρ a) (f x) = _
  rw [LinearEquiv.conj_apply_apply,f.symm_apply_apply]

/-- A convenient auxiliary real form can have a different signature from C. -/
structure Realization (C : ClassicalSpace V) where
  s : Kind
  A : RowModel
  hs : RowType A.space s 0
  t : Normal A.space
  g : A.V ≃ₗ[ℂ] V
  form : ∀ x y, C.B (g x) (g y) = A.space.B x y

namespace Realization
variable (P : Realization C)

def hom := transfer P.g P.t.hom

theorem skew : Skew C P.hom :=
  transfer_skew (C := P.A.space) P.t.skew P.form

theorem acts : Respects P.t.hom P.hom P.g := transfer_action _ _

end Realization

variable [FiniteDimensional ℂ V] {T : Module.End ℂ V}

theorem realize_E (ht : T ∈ C.g) (hc : HasColumns T xs) :
    ∃ P : Realization C, P.hom Sl.E = T := by
  let o : Bool := decide (C.ε = 1)
  have he : C.ε = if o then 1 else -1 := by
    rcases C.ε_cases with h|h <;> norm_num [o,h]
  let s : Kind := if o then .D else .C
  have ho : orthogonal s = o := by unfold s; cases o <;> rfl
  obtain ⟨E,hE,rfl⟩ := (show Partition (orthogonal s) xs by
    rw [ho]; exact hc.partition ht he).signed (by unfold s; cases o <;> rfl)
  let A := RowModel.model s (sig E)
  have hs : RowType A.space s 0 := RowModel.type _ _
  have hz : A.space.gradingSignature = sig E := RowModel.signature hE.signature
  obtain ⟨t,hn,hr,_⟩ := realize hs hE hz.symm
  have hh := t.e.read_columns hn
  rw [hr] at hh
  obtain ⟨g,hg,ha⟩ := (nilpotent_isometry (by rw [hs.sign,ho,he])
    t.e.skew ht hh).mpr hc
  refine ⟨⟨s,A,hs,t,g,hg⟩,?_⟩
  change g.conj (t.hom Sl.E) = _
  rw [St.map_E]
  ext y
  rw [LinearEquiv.conj_apply_apply,← ha,g.apply_symm_apply]


theorem realize_e (ht : T ∈ C.g) (hn : IsNilpotent T) :
    ∃ P : Realization C, P.hom Sl.e = T := by
  obtain ⟨l,hl⟩ := hn
  have hc := (columns_smul (neg_ne_zero.mpr I_ne_zero)).mpr (nilpotent_columns hl)
  obtain ⟨P,hp⟩ := realize_E (C.g.smul_mem (-I) ht) hc
  exact ⟨P,by rw [act_e,hp,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]⟩

theorem model (h : Skew C ρ) :
    ∃ P : Realization C, Respects P.t.hom ρ P.g := by
  obtain ⟨k,hk⟩ := raising ρ
  obtain ⟨P,hp⟩ := realize_E (h _) (nilpotent_columns hk)
  obtain ⟨u,hu,ha⟩ := unique_E P.skew h (by rw [hp]; exact KS.mem _ _)
  refine ⟨⟨P.s,P.A,P.hs,P.t,P.g.trans u,fun x y ↦ (hu _ _).trans (P.form x y)⟩,?_⟩
  exact fun a x ↦ (ha a (P.g x)).trans (congrArg u (P.acts a x))

end JM

end BMSZ.Cayley

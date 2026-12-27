import CombUnipotent.Analysis.IntegralFockMap

/-! # The algebraic joint Lie and compact coinvariant quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}

def alg (F : Layers V X) := ⨆ n, F.space n

theorem mem_alg {x : X} : x ∈ alg F ↔ ∃ n, x ∈ F.space n :=
  Submodule.mem_iSup_of_directed F.space F.mono.directed_le

def algebraic {n : ℕ} (x : F.space n) : alg F := ⟨x.val,mem_alg.mpr ⟨n,x.property⟩⟩

def projection (F : Layers V X) : X →ₗ[ℂ] alg F :=
  ((alg F).subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (alg F).subtype_injective)).choose

theorem projection_val (x : alg F) : projection F x.val = x :=
  DFunLike.congr_fun ((alg F).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (alg F).subtype_injective)).choose_spec x

structure Joint (F : Layers V X) (ι J K : Type*) where
  oscillator : J → Module.End ℂ (Pol ι)
  source : J → Module.End ℂ (alg F)
  compact : K → Module.End ℂ (Pol ι)
  move : K → Module.End ℂ (alg F)

namespace Joint
variable {ι J K : Type*} (D : Joint F ι J K)

def relations : Submodule ℂ (Pol ι ⊗[ℂ] alg F) :=
  Submodule.span ℂ {z |
    (∃ j p x, D.oscillator j p ⊗ₜ[ℂ] x + p ⊗ₜ[ℂ] D.source j x = z) ∨
    (∃ k p x, D.compact k p ⊗ₜ[ℂ] D.move k x - p ⊗ₜ[ℂ] x = z)}

abbrev Lift := (Pol ι ⊗[ℂ] alg F) ⧸ D.relations

def value : Pol ι →ₗ[ℂ] X →ₗ[ℂ] D.Lift :=
  (((TensorProduct.mk ℂ (Pol ι) (alg F)).compl₂ (projection F)).compr₂ D.relations.mkQ)

theorem value_apply (p : Pol ι) (x : X) :
    D.value p x = D.relations.mkQ (p ⊗ₜ[ℂ] projection F x) := rfl

theorem value_alg (p : Pol ι) (x : alg F) :
    D.value p x.val = D.relations.mkQ (p ⊗ₜ[ℂ] x) := by rw [value_apply,projection_val]

theorem lie (j : J) (p : Pol ι) (x : alg F) :
    D.value (D.oscillator j p) x.val + D.value p (D.source j x).val = 0 := by
  rw [D.value_alg,D.value_alg,← map_add]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (.inl ⟨j,p,x,rfl⟩))

theorem invariant (k : K) (p : Pol ι) (x : alg F) :
    D.value (D.compact k p) (D.move k x).val = D.value p x.val := by
  rw [D.value_alg,D.value_alg,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (.inr ⟨k,p,x,rfl⟩))

theorem spans :
    Submodule.span ℂ {y | ∃ (p : Pol ι) (m : ℕ) (x : F.space m), D.value p x.val = y} = ⊤ := by
  apply eq_top_iff.mpr
  intro y hy
  clear hy
  obtain ⟨z,rfl⟩ := D.relations.mkQ_surjective y
  induction z using TensorProduct.inductionOn with
  | tmul p x =>
    obtain ⟨m,hx⟩ := mem_alg.mp x.property
    exact Submodule.subset_span ⟨p,m,⟨_,hx⟩,D.value_alg p x⟩
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

structure Central (t : Module.End ℂ (Pol ι)) : Prop where
  lie : ∀ j p, t (D.oscillator j p) = D.oscillator j (t p)
  compact : ∀ k p, t (D.compact k p) = D.compact k (t p)

variable {D} {t : Module.End ℂ (Pol ι)}

def Central.induced (h : D.Central t) : Module.End ℂ D.Lift :=
  D.relations.mapQ D.relations (t.rTensor (alg F)) (by
    apply Submodule.span_le.mpr
    rintro _ (⟨j,p,x,rfl⟩|⟨k,p,x,rfl⟩)
    · rw [SetLike.mem_coe,Submodule.mem_comap,map_add,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,h.lie]
      exact Submodule.subset_span (.inl ⟨j,t p,x,rfl⟩)
    rw [SetLike.mem_coe,Submodule.mem_comap,map_sub,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,h.compact]
    exact Submodule.subset_span (.inr ⟨k,t p,x,rfl⟩))

theorem Central.apply (h : D.Central t) (p : Pol ι) (x : X) :
    h.induced (D.value p x) = D.value (t p) x := rfl

end Joint
end BMSZ.Analysis.SectionTen.Moment.Fock

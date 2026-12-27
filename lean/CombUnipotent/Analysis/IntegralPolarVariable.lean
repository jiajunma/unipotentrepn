import CombUnipotent.Analysis.IntegralPolarRelation

/-! # Testing tensor relations after a local change of frame -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
open Module MvPolynomial
open scoped Classical TensorProduct

variable {ι M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

variable {T : Type*} [AddCommGroup T] [Module ℂ T]
  {Z : Set (ι → ℂ)} {f g : (ι → ℂ) → M} {v w : T}
  {η : MvPolynomial ι ℂ →ₗ[ℂ] M →ₗ[ℂ] T}

variable {x : ι → ℂ}

theorem variable_generator (hη : Balanced η)
    (B : (ι → ℂ) → N →ₗ[ℂ] M →ₗ[ℂ] M)
    (hb : ∀ n m, Presents η (fun z ↦ B z n m) 0)
    {r : (ι → ℂ) → N} (hr : Expression r) (hf : Expression f) :
    Presents η (fun z ↦ B z (r z) (f z)) 0 := by
  induction hr with
  | add _ _ h j => simp only [map_add,LinearMap.add_apply]; exact h.add_zero j
  | pure p n =>
    simp only [map_smul,LinearMap.smul_apply]
    apply Presents.multiply _ hη
    induction hf with
    | add _ _ h j => simp only [map_add]; exact h.add_zero j
    | pure q m =>
      simp only [map_smul]
      exact (hb n m).multiply hη q

theorem variable_relation (hη : Balanced η)
    (B : (ι → ℂ) → N →ₗ[ℂ] M →ₗ[ℂ] M)
    (hb : ∀ n m, Presents η (fun z ↦ B z n m) 0)
    {r : (ι → ℂ) → N} (hr : Local Z x r) (hf : Local Z x f) :
    Relation η Z x (fun z ↦ B z (r z) (f z)) := by
  obtain ⟨d,hd,R,hR,he⟩ := hr
  obtain ⟨e,he',F,hF,hh⟩ := hf
  refine ⟨d*e,by rw [map_mul]; exact mul_ne_zero hd he',_,variable_generator hη B hb hR hF,?_⟩
  intro z hz
  simp only [he z hz,hh z hz,map_smul,LinearMap.smul_apply,map_mul,mul_smul]
  exact smul_comm _ _ _

theorem variable_kernel (hη : Balanced η)
    (A : (ι → ℂ) → M →ₗ[ℂ] M) (K : Submodule ℂ M)
    (h : ∀ m ∈ K, Relation η Z x (fun z ↦ A z m))
    (hf : Local Z x f) (hk : ∀ z ∈ Z, f z ∈ K) :
    Relation η Z x (fun z ↦ A z (f z)) := by
  obtain ⟨U,hU⟩ := K.exists_isCompl
  let e := K.subtype.comp (K.projectionOnto U hU)
  have hi (z) (hz : z ∈ Z) : e (f z) = f z :=
    congrArg K.subtype (Submodule.projectionOnto_apply_left hU ⟨_,hk z hz⟩)
  obtain ⟨d,hd,F,hF,he⟩ := hf
  have aux {G} (hG : Expression G) :
      Relation η Z x (fun z ↦ A z (e (G z))) := by
    induction hG with
    | pure p m =>
      simp only [map_smul]
      exact (h _ (K.projectionOnto U hU m).prop).multiply hη _
    | add _ _ a b =>
      simp only [map_add]
      exact Relation.add hη a b
  apply Relation.cancel hd
  apply (aux hF).congr
  intro z hz
  simp only [he z hz,map_smul,hi z hz]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular

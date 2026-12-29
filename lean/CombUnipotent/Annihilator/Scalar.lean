import CombUnipotent.Annihilator.Characters

/-!
# Exact central character from the module hypotheses

The highest weight argument uses cyclicity. In the real case one first
passes to a simple differentiated quotient with the same annihilator.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall BMSZ.Theory BMSZ.Theory.Annihilator TypeAPacket
open scoped Classical

section Algebra
variable {A : Type} [Ring A] [Algebra ℂ A] {M N : Fibre A} {χ : Character A}

theorem generalized_of_over (h : Over χ M.ann) : Generalized χ M := by
  intro v
  refine ⟨1,by decide,fun l hl he ↦ ?_⟩
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hl
  simpa using mem.mp (h z (he z List.mem_cons_self)) v

theorem Generalized.image (h : Generalized χ M) (q : M.V →ₗ[ℂ] N.V)
    (onto : Function.Surjective q) (eq : ∀ r v, q (M.d r v) = N.d r (q v)) :
    Generalized χ N := by
  intro v
  obtain ⟨u,rfl⟩ := onto v
  obtain ⟨n,hn,he⟩ := h u
  exact ⟨n,hn,fun l hl hk ↦ by rw [← eq,he _ hl hk,map_zero]⟩

theorem Generalized.over (h : Generalized χ M) (s : M.Simple) : Over χ M.ann := by
  intro z hz
  obtain ⟨v,hv,he⟩ := h.eigen s.1 z
  rw [hz,zero_smul] at he
  let U := LinearMap.ker (M.d z.val)
  have hu (r : A) (x : M.V) (hx : x ∈ U) : M.d r x ∈ U := by
    change M.d z.val (M.d r x) = 0
    rw [← mul_apply_eq_comp,← map_mul,← Subalgebra.mem_center_iff.mp z.prop,map_mul,
      mul_apply_eq_comp,show M.d z.val x = 0 from hx,map_zero]
  rcases s.2 U hu with hb|ht
  · have h₀ : v ∈ U := he
    rw [hb,Submodule.mem_bot] at h₀
    exact (hv h₀).elim
  · exact mem.mpr fun x ↦ show x ∈ U from ht.ge Submodule.mem_top

end Algebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}
  {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}

/-- This also applies to disconnected groups of Harish-Chandra class. -/
theorem HCModule.primitive {X : HCModule S} (s : X.Simple)
    {χ : Character D.U} (h : Generalized χ X.M) : PrimitiveAt χ X.M.ann := by
  obtain ⟨e⟩ := simpleQuotients D.U X.M s.1 X.generated
  let q := X.quotient s e D.innerStability
  have hg : Generalized χ q.Q := h.image q.q q.surj q.linear
  rw [q.equal]
  exact ⟨hg.over q.simple,q.Q,q.simple,rfl⟩

theorem Central.cyclic (c : Central R) (ν : B.Weight) (M : Fibre D.U) (v : M.V)
    (rel : R.relations ν ≤ PBW.relations M v) (gen : ∀ x : M.V, ∃ r, M.d r v = x) :
    Over (c.χ ν) M.ann := by
  intro z hz
  have he := c.on_verma ν z
  rw [hz,map_zero,sub_zero] at he
  have hzv : M.d z.val v = 0 := rel he
  apply mem.mpr
  intro x
  obtain ⟨r,rfl⟩ := gen x
  rw [← mul_apply_eq_comp,← map_mul,← Subalgebra.mem_center_iff.mp z.prop,
    map_mul,mul_apply_eq_comp,hzv,map_zero]

namespace Standards
variable (Z : Standards R Y) (c : Central R)

theorem head (ν : B.Weight) : Over (c.χ ν) (Y.obj (Z.label ν)).ann := by
  obtain ⟨_,v,_,h,e⟩ := Z.quotient ν
  exact c.cyclic ν _ v h e

theorem classification (h : Function.Bijective Z.label) : Z.Classification c :=
  ⟨h,fun ν ↦ generalized_of_over (Z.head c ν)⟩

theorem over (ν : B.Weight) : Over (c.χ ν) (Z.obj ν).ann :=
  c.cyclic ν _ (Z.generator ν) (Z.kernel ν).ge (Z.cyclic ν)

theorem factor (ν : B.Weight) (j : I) (hj : j ∈ Z.factors ν) :
    Generalized (c.χ ν) (Y.obj j) :=
  generalized_of_over fun z hz ↦ (Z.series ν).lower j hj (Z.over c ν z hz)

theorem in_block (ν : B.Weight) :
    Z.verma ν ∈ Products.block Y.obj (c.χ ν) :=
  classOf_mem _ _ fun j hj ↦ basic _ (Z.factor c ν j hj)

end Standards

end BMSZ.Counting.Continuation.AV

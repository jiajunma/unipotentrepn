import CombUnipotent.Analysis.FormQuotient

/-!
# Maps of the integral quotients of Construction §§7.2 and 7.3

There are two distinct reasons why the integral kernel may pull back
exactly. On the open cell this is the cutoff lemma. For an inclusion
of principal series it is restriction of contragredient vectors.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact

variable {E F U V W Z : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]

abbrev Star (A : Pairing E F) := E ⧸ A.ker

theorem mem_radical (A : Pairing E F) (x : E) : x ∈ A.ker ↔ ∀ y, A x y = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h y ↦ by rw [h]; rfl,fun h ↦ LinearMap.ext h⟩

/-- The condition for a linear map to descend. -/
def Carries (A : Pairing E F) (B : Pairing U V) (i : E →ₗ[ℂ] U) : Prop :=
  A.ker ≤ B.ker.comap i

variable {A : Pairing E F} {B : Pairing U V} {C : Pairing W Z}
  {i : E →ₗ[ℂ] U} {j : U →ₗ[ℂ] W}

def Carries.map (h : Carries A B i) : Star A →ₗ[ℂ] Star B :=
  A.ker.mapQ B.ker i h

@[simp] theorem Carries.map_mk (h : Carries A B i) (x : E) :
    h.map (A.ker.mkQ x) = B.ker.mkQ (i x) := rfl

theorem carries_id (A : Pairing E F) : Carries A A LinearMap.id := fun _ h ↦ h

@[simp] theorem map_id (A : Pairing E F) : (carries_id A).map = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective x
  rfl

theorem Carries.comp (g : Carries B C j) (h : Carries A B i) :
    Carries A C (j.comp i) := fun _ hx ↦ g (h hx)

theorem Carries.map_comp (g : Carries B C j) (h : Carries A B i) :
    (g.comp h).map = g.map.comp h.map := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective x
  rfl

theorem Carries.map_injective_iff (h : Carries A B i) :
    Function.Injective h.map ↔ B.ker.comap i = A.ker := by
  constructor
  · intro hin
    refine le_antisymm (fun x hx ↦ ?_) h
    apply (Submodule.Quotient.mk_eq_zero A.ker).mp
    apply hin
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero B.ker).mpr hx
  · intro he
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero A.ker).mpr
    rw [← he]
    exact (Submodule.Quotient.mk_eq_zero B.ker).mp hz

theorem Carries.map_surjective (h : Carries A B i) (hi : Function.Surjective i) :
    Function.Surjective h.map := by
  intro z
  obtain ⟨u,rfl⟩ := B.ker.mkQ_surjective z
  obtain ⟨x,rfl⟩ := hi u
  exact ⟨A.ker.mkQ x,rfl⟩

theorem Carries.equivariant (h : Carries A B i) {L : E →ₗ[ℂ] E} {R : F →ₗ[ℂ] F}
    {L' : U →ₗ[ℂ] U} {R' : V →ₗ[ℂ] V}
    (a : Pairing.Adjoint A L R) (b : Pairing.Adjoint B L' R')
    (he : ∀ x, i (L x) = L' (i x)) (z : Star A) :
    h.map (a.action z) = b.action (h.map z) := by
  obtain ⟨x,rfl⟩ := A.ker.mkQ_surjective z
  simp only [Pairing.Adjoint.action_mk,Carries.map_mk,he]

theorem Carries.continuous [TopologicalSpace E] [TopologicalSpace U]
    (h : Carries A B i) (hi : Continuous i) : Continuous h.map := by
  rw [A.ker.isQuotientMap_mkQ.continuous_iff]
  exact B.ker.continuous_mkQ.comp hi

/-- The contravariant map on the second variable. -/
def DualMap (A : Pairing E F) (B : Pairing U V) (i : E →ₗ[ℂ] U) (r : V →ₗ[ℂ] F) : Prop :=
  ∀ x v, B (i x) v = A x (r v)

variable {r : V →ₗ[ℂ] F}

theorem DualMap.carries (h : DualMap A B i r) : Carries A B i := by
  intro x hx
  exact (mem_radical B _).mpr fun v ↦ (h x v).trans ((mem_radical A _).mp hx _)

theorem DualMap.injective (h : DualMap A B i r) (hr : Function.Surjective r) :
    Function.Injective h.carries.map := by
  apply h.carries.map_injective_iff.mpr
  refine le_antisymm (fun x hx ↦ ?_) h.carries
  refine (mem_radical A _).mpr fun y ↦ ?_
  obtain ⟨v,rfl⟩ := hr y
  exact (h x v).symm.trans ((mem_radical B _).mp hx v)

theorem DualMap.injective_of_dense [TopologicalSpace F] (h : DualMap A B i r)
    (hc : ∀ x, Continuous (A x)) (hr : DenseRange r) : Function.Injective h.carries.map := by
  apply h.carries.map_injective_iff.mpr
  refine le_antisymm (fun x hx ↦ ?_) h.carries
  have he : A x ∘ r = fun _ ↦ (0 : ℂ) :=
    funext fun v ↦ (h x v).symm.trans ((mem_radical B _).mp hx v)
  exact (mem_radical A _).mpr fun y ↦ congrFun (hr.equalizer (hc x) continuous_const he) y

end BMSZ.Analysis.StarExact

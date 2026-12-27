import CombUnipotent.Analysis.IntegralThetaFiltration

/-! # Exact sequences with stable submodules -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap
open scoped Classical

universe u
variable {S H B : Type*} [CommRing S] [AddCommGroup B] [PartialOrder B]
  {L M N : Type u} [AddCommGroup L] [Module S L] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N]
  {I : Ideal S} {v : H → L →+ L} {w : H → M →+ M} {t : H → N →+ N}
  {U A : Submodule S L} {P : Submodule S M} {T : Submodule S N}

structure Seq (v : H → L →+ L) (w : H → M →+ M) (t : H → N →+ N) where
  j : L →ₗ[S] M
  q : M →ₗ[S] N
  inj : Function.Injective j
  onto : Function.Surjective q
  exact : j.range = q.ker
  left : ∀ h x, j (v h x) = w h (j x)
  right : ∀ h y, q (w h y) = t h (q y)

namespace Seq

def sub (hp : Stable w P) : Seq (S := S) hp.restrict w hp.modulo where
  j := P.subtype
  q := P.mkQ
  inj := Subtype.val_injective
  onto := P.mkQ_surjective
  exact := (Submodule.range_subtype _).trans P.ker_mkQ.symm
  left _ _ := rfl
  right _ _ := rfl

variable (e : Seq (S := S) v w t)

theorem qj (x : L) : e.q (e.j x) = 0 :=
  mem_ker.mp (e.exact ▸ (show e.j x ∈ e.j.range from ⟨x,rfl⟩))

theorem pre_stable (hp : Stable w P) : Stable v (P.comap e.j) := by
  intro h x hx
  rw [Submodule.mem_comap,e.left]
  exact hp h _ hx

theorem image (I : Ideal S) : (multiple M I).map e.q = multiple N I := by
  rw [multiple,Submodule.map_smul'',Submodule.map_top,range_eq_top.mpr e.onto]
  rfl

theorem pre_le (I : Ideal S) : multiple L I ≤ (multiple M I).comap e.j := by
  rw [← Submodule.map_le_iff_le_comap,multiple,Submodule.map_smul'']
  exact smul_mono_right _ le_top

def inside (hp : Stable w P) (ht : Stable t T) (he : P.map e.q = T) :
    Seq (S := S) (e.pre_stable hp).restrict hp.restrict ht.restrict where
  j := e.j.restrict (fun _ h ↦ h)
  q := e.q.restrict (fun y hy ↦ he ▸ (show e.q y ∈ P.map e.q from ⟨y,hy,rfl⟩))
  inj _ _ h := Subtype.ext (e.inj (congrArg Subtype.val h))
  onto z := by
    obtain ⟨y,hy,hz⟩ := show z.val ∈ P.map e.q from he.symm ▸ z.prop
    exact ⟨⟨y,hy⟩,Subtype.ext hz⟩
  exact := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (e.qj x.val)
    intro hy
    obtain ⟨x,hx⟩ := show y.val ∈ e.j.range from e.exact.symm ▸
      (show y.val ∈ e.q.ker from mem_ker.mpr (congrArg Subtype.val (mem_ker.mp hy)))
    exact ⟨⟨x,show e.j x ∈ P from hx.symm ▸ y.prop⟩,Subtype.ext hx⟩
  left h x := Subtype.ext (e.left h x.val)
  right h y := Subtype.ext (e.right h y.val)


def outside (hp : Stable w P) (ht : Stable t T) (he : P.map e.q = T) :
    Seq (S := S) (e.pre_stable hp).modulo hp.modulo ht.modulo where
  j := (P.comap e.j).mapQ P e.j le_rfl
  q := P.mapQ T e.q (Submodule.map_le_iff_le_comap.mp he.le)
  inj := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨x,rfl⟩ := (P.comap e.j).mkQ_surjective x
    exact fun h ↦ (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.Quotient.mk_eq_zero P).mp h)
  onto z := by
    obtain ⟨z,rfl⟩ := T.mkQ_surjective z
    obtain ⟨y,rfl⟩ := e.onto z
    exact ⟨P.mkQ y,rfl⟩
  exact := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := (P.comap e.j).mkQ_surjective x
      change T.mkQ (e.q (e.j x)) = 0
      rw [e.qj,map_zero]
    obtain ⟨y,rfl⟩ := P.mkQ_surjective y
    intro hy
    have hq : e.q y ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (mem_ker.mp hy)
    rw [← he] at hq
    obtain ⟨z,hz,hy'⟩ := hq
    have hm : y-z ∈ e.j.range := by rw [e.exact,mem_ker,map_sub,hy',sub_self]
    obtain ⟨x,hx⟩ := hm
    refine ⟨(P.comap e.j).mkQ x,?_⟩
    change P.mkQ (e.j x) = P.mkQ y
    rw [hx,map_sub,show P.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero P).mpr hz,sub_zero]
  left h x := by
    obtain ⟨x,rfl⟩ := (P.comap e.j).mkQ_surjective x
    exact congrArg P.mkQ (e.left h x)
  right h y := by
    obtain ⟨y,rfl⟩ := P.mkQ_surjective y
    exact congrArg T.mkQ (e.right h y)

end Seq

end BMSZ.Analysis.SectionTen.Moment.Cycle

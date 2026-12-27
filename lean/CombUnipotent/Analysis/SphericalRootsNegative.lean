import CombUnipotent.Analysis.SphericalRootsRawBridge

/-! # Constructing the negative root subgroup from the positive chart -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Topology
open scoped Pointwise

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K : Subgroup G} (C : Triangular.Chart B (w o))

def nilradical : Subgroup B where
  carrier := {b | C.H b = 0}
  one_mem' := C.H_one
  mul_mem' := by
    intro b c hb hc
    change C.H (b*c) = 0
    rw [C.H_mul,show C.H b = 0 from hb,show C.H c = 0 from hc,add_zero]
  inv_mem' := by
    intro b hb
    change C.H b⁻¹ = 0
    rw [C.H_inv,show C.H b = 0 from hb,neg_zero]

def negative (u : G) : Subgroup G :=
  (nilradical C).map ((MulAut.conj u).toMonoidHom.comp B.subtype)

theorem negative_iff (u g : G) :
    g ∈ negative C u ↔ ∃ x : Coord n, opposite C u x = g := by
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨(C.split.symm b).2,?_⟩
    have he : C.split (0,(C.split.symm b).2) = b := by
      rw [← show C.H b = 0 from hb,Triangular.Chart.H,Prod.mk.eta,C.split.apply_symm_apply]
    rw [opposite,he]
    rfl
  · rintro ⟨x,rfl⟩
    refine ⟨C.split (0,x),?_,rfl⟩
    change C.H (C.split (0,x)) = 0
    rw [Triangular.Chart.H,C.split.symm_apply_apply]

variable [IsTopologicalGroup G] [T2Space G]

theorem negative_closed (u : G) : IsClosedEmbedding (opposite C u) := by
  have he : IsClosedEmbedding (fun x : Coord n ↦ ((0 : Coord R.rank),x)) := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap
      (continuous_const.prodMk continuous_id') (fun _ _ h ↦ congrArg Prod.snd h) ?_
    intro U hu
    rw [show (fun x : Coord n ↦ ((0 : Coord R.rank),x)) '' U = {0} ×ˢ U by
      ext p
      rcases p with ⟨a,b⟩
      simp [and_comm,eq_comm]]
    exact isClosed_singleton.prod hu
  exact (Homeomorph.mulRight u⁻¹).isClosedEmbedding.comp
    ((Homeomorph.mulLeft u).isClosedEmbedding.comp
      (C.closed.isClosedEmbedding_subtypeVal.comp (C.split.isClosedEmbedding.comp he)))

theorem negative_compact [CompactSpace K] (u : K) {g : G}
    (hg : g ∈ negative C u) (hk : g ∈ K) : g = 1 := by
  obtain ⟨x,rfl⟩ := (negative_iff C u _).mp hg
  have hb : (C.split (0,x) : G) ∈ K := by
    simpa only [opposite,mul_assoc,inv_mul_cancel,inv_mul_cancel_left,mul_one] using
      K.mul_mem (K.inv_mem u.property) (K.mul_mem hk u.property)
  rw [opposite,C.intersection _ hb,Subgroup.coe_one,mul_one,mul_inv_cancel]

end BMSZ.Analysis.Positive.ClassicalRoots

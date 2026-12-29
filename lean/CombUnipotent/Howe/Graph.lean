import CombUnipotent.Howe.Relation
import CombUnipotent.Howe.Multiplicity

/-!
# The two directions of the smooth quotient graph

On the source use the equalizer of the two families of operators. On the
target use the closed linear span of the joint image. The first surviving
column makes the equalizer nonzero and the joint image proper. This is the
matrix coefficient form of the projection argument on p. 547 of Howe.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair

open BMSZ.Howe

variable {P : Pair} {X U : Action P.source.G} {Y Z : Action P.target.G}
  {N : Submodule ℂ P.W.V} {C : P.Column N}

namespace Joint
variable (b : P.Joint X Y)

/-- Equality at a column propagates to equality on the source projections. -/
theorem propagate (a : P.Joint U Y) (hn : b.Kills N) (hm : a.Kills N)
    {x u} (he : b.B x C.v = a.B u C.v) (w) : b.B x (C.p w) = a.B u (C.p w) := by
  have hc : IsClosed ((b.B x).eqLocus (a.B u) : Set P.W.V) :=
    isClosed_eq (b.continuous_right x) (a.continuous_right u)
  have hle : N ≤ (b.B x).eqLocus (a.B u) :=
    fun z hz ↦ (show b.B x z = 0 from hn x hz).trans (show a.B u z = 0 from hm u hz).symm
  refine Submodule.topologicalClosure_minimal _ (sup_le hle (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr ?_))) hc (C.targetCyclic w)
  intro g
  change b.B x (P.W.act (g, 1) C.v) = a.B u (P.W.act (g, 1) C.v)
  rw [b.target_act, a.target_act, he]

/-- The closed relation on the inputs, for a fixed common target. -/
theorem source_relation (D : P.DegreeSpaces) (a : P.Joint U Y)
    (hx : X ∈ P.source.cw) (hu : U ∈ P.source.cw)
    (hy : Y ∈ P.target.cw) (sy : Y.Simple) (hb : b.Nonzero) (ha : a.Nonzero) :
    Nonempty (Relation X U) := by
  obtain ⟨d, C, hc, hn, hm, h⟩ := b.first D hb a
  have hr := b.same_target a (hc.1 _ hx) (hc.1 _ hu) (hc.2 _ hy) hb ha sy hn hm
  obtain ⟨x, u, he, hz⟩ : ∃ x u, b.B x C.v = a.B u C.v ∧ b.B x C.v ≠ 0 := by
    rcases h with ⟨x, h⟩ | ⟨u, h⟩
    · obtain ⟨u, he⟩ := hr.le (LinearMap.mem_range_self _ x)
      exact ⟨x, u, he.symm, h⟩
    obtain ⟨x, he⟩ := hr.ge (LinearMap.mem_range_self _ u)
    exact ⟨x, u, he, fun h₀ ↦ h (he.symm.trans h₀)⟩
  obtain ⟨e, _, h₁⟩ := hc.1 _ hx
  obtain ⟨f, _, h₂⟩ := hc.1 _ hu
  let S : Submodule ℂ (X.V × U.V) :=
    (b.B.comp (LinearMap.fst ℂ _ _)).eqLocus (a.B.comp (LinearMap.snd ℂ _ _))
  have heq (y z) : (y, z) ∈ S ↔ ∀ w, b.B y w = a.B z w :=
    ⟨fun h w ↦ LinearMap.congr_fun h w, fun h ↦ LinearMap.ext h⟩
  have hS : (e x, f u) ∈ S := by
    apply (heq _ _).mpr
    intro w
    rw [b.transfer_source (C := C) h₁, a.transfer_source (C := C) h₂]
    exact b.propagate a hn hm he w
  have hx₀ : b.B (e x) C.v ≠ 0 := by
    rw [b.transfer_source (C := C) h₁, C.left]
    exact hz
  refine ⟨⟨S, ?_, ?_, ?_, ⟨_, _, hS, ?_⟩, ⟨_, _, hS, ?_⟩⟩⟩
  · have he' : (S : Set (X.V × U.V)) = ⋂ w, {z | b.B z.1 w = a.B z.2 w} := by
      ext ⟨y, z⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact heq y z
    rw [he']
    exact isClosed_iInter fun w ↦ isClosed_eq ((b.continuous_left w).comp continuous_fst)
      ((a.continuous_left w).comp continuous_snd)
  · intro k y z h
    apply (heq _ _).mpr
    intro w
    rw [← inv_inv k, ← b.source_act, ← a.source_act]
    exact (heq y z).mp h _
  · intro h
    have h' := (heq x 0).mp (h.symm ▸ Submodule.mem_top) C.v
    exact hz (by simpa using h')
  · intro h
    exact hx₀ (by rw [h, map_zero]; rfl)
  intro h
  exact hx₀ (by rw [(heq _ _).mp hS, h, map_zero]; rfl)

/-- The closed linear span in the two targets. -/
def pairedImage (a : P.Joint X Z) : Submodule ℂ (Y.V × Z.V) :=
  orbitSpan fun t : X.V × P.W.V ↦ (b.B t.1 t.2, a.B t.1 t.2)

theorem mem_pairedImage (a : P.Joint X Z) (x w) :
    (b.B x w, a.B x w) ∈ b.pairedImage a :=
  mem_orbitSpan _ (x, w)

/-- The compact column compresses the joint image into one finite-dimensional
space. This step rules out the projection onto just one of the two factors. -/
theorem pairedImage_ne_top (a : P.Joint X Z) (sx : X.Simple)
    (hx : C.OnSource X) (hy : C.OnTarget Y) (hz : C.OnTarget Z)
    (hn : b.Kills N) (hm : a.Kills N) (hb : b.Nonzero) (ha : a.Nonzero)
    (h : (∃ x, b.B x C.v ≠ 0) ∨ ∃ x, a.B x C.v ≠ 0) : b.pairedImage a ≠ ⊤ := by
  obtain ⟨x, hx₀⟩ : ∃ x, b.B x C.v ≠ 0 := by
    rcases h with h | ⟨x, h⟩
    · exact h
    exact ⟨x, a.same_source b hx hb sx hn h⟩
  obtain ⟨e, hf, he⟩ := hx
  obtain ⟨r, hr⟩ := hy
  obtain ⟨s, hs⟩ := hz
  let l := (b.atVector C.v).prod (a.atVector C.v)
  let R := LinearMap.range l
  have : FiniteDimensional ℂ R := by
    have hle : R ≤ (LinearMap.range e).map l := by
      rintro _ ⟨u, rfl⟩
      refine ⟨e u, LinearMap.mem_range_self _ _, Prod.ext ?_ ?_⟩
      · exact (b.transfer_source (C := C) he u C.v).trans (congrArg (b.B u) C.left)
      exact (a.transfer_source (C := C) he u C.v).trans (congrArg (a.B u) C.left)
    exact Submodule.finiteDimensional_of_le hle
  have hc : IsClosed (R : Set (Y.V × Z.V)) := R.isClosed_of_finiteDimensional
  let t := r.prodMap s
  have hle : b.pairedImage a ≤ R.comap t.toLinearMap := by
    apply orbitSpan_le (hc.preimage t.continuous)
    rintro ⟨u, w⟩
    change (r (b.B u w), s (a.B u w)) ∈ R
    rw [b.transfer_target (C := C) hr, a.transfer_target (C := C) hs]
    refine cyclic_image (C.sourceCyclic w) ((b.B u).prod (a.B u))
      ((b.continuous_right u).prodMk (a.continuous_right u)) hc ?_ ?_
    · intro v hv
      change (b.B u v, a.B u v) ∈ R
      rw [show b.B u v = 0 from hn u hv, show a.B u v = 0 from hm u hv]
      exact R.zero_mem
    exact fun k ↦ ⟨X.act k⁻¹ u, Prod.ext (b.source_act k u _).symm (a.source_act k u _).symm⟩
  intro ht
  have hR : (r (b.B x C.v), s 0) ∈ R :=
    hle (show (b.B x C.v, 0) ∈ b.pairedImage a from ht.symm ▸ Submodule.mem_top)
  rw [b.transfer_target (C := C) hr, C.right, map_zero] at hR
  obtain ⟨u, hu⟩ := hR
  have h₁ : b.B u C.v = b.B x C.v := congrArg Prod.fst hu
  have h₂ : a.B u C.v = 0 := congrArg Prod.snd hu
  exact b.same_source a ⟨e, hf, he⟩ ha sx hm (x := u) (fun h₀ ↦ hx₀ (h₁.symm.trans h₀)) h₂

theorem target_relation (D : P.DegreeSpaces) (a : P.Joint X Z)
    (hx : X ∈ P.source.cw) (sx : X.Simple) (hy : Y ∈ P.target.cw)
    (hz : Z ∈ P.target.cw) (hb : b.Nonzero) (ha : a.Nonzero) :
    ∃ R : Relation Y Z, ∀ x w, (b.B x w, a.B x w) ∈ R.space := by
  obtain ⟨d, C, hc, hn, hm, h⟩ := b.first D hb a
  have hp := b.pairedImage_ne_top a sx (hc.1 _ hx) (hc.2 _ hy) (hc.2 _ hz) hn hm hb ha h
  have hcl : IsClosed (b.pairedImage a : Set (Y.V × Z.V)) := isClosed_closure
  obtain ⟨x, w, bx⟩ := hb
  obtain ⟨u, v, au⟩ := ha
  refine ⟨⟨b.pairedImage a, hcl, ?_, hp, ⟨_, _, b.mem_pairedImage a x w, bx⟩,
    ⟨_, _, b.mem_pairedImage a u v, au⟩⟩, b.mem_pairedImage a⟩
  intro g y z h
  let f := (Y.act g).prodMap (Z.act g)
  have hf : Continuous f := (Y.cont g).prodMap (Z.cont g)
  have hi : b.pairedImage a ≤ (b.pairedImage a).comap f := by
    apply orbitSpan_le (hcl.preimage hf)
    rintro ⟨x, w⟩
    change (Y.act g (b.B x w), Z.act g (a.B x w)) ∈ b.pairedImage a
    rw [← b.target_act, ← a.target_act]
    exact b.mem_pairedImage a _ _
  exact hi h

end Joint
end BMSZ.Theory.GoodCoinvariant.Pair

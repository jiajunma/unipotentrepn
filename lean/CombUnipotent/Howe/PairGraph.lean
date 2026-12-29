import CombUnipotent.Howe.PairMultiplicity
import CombUnipotent.Howe.Quotients

/-!
# The closed relation between two paired quotients

Compress the simultaneous image into the product of the two finite
column spaces. Simplicity on the source shows that this compressed
image cannot contain just one nonzero coordinate.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair
open BMSZ.Howe InducedUnitary

variable {P : Pair} {X U : Action P.source.G} {Y Z : Action P.target.G}
  {N : Submodule ℂ P.W.V} {C : P.Column N}

namespace Slices
variable (b : P.Slices X Y)

/-- The closed linear span in the two targets. -/
def pairedImage (a : P.Slices X Z) : Submodule ℂ (Y.V × Z.V) :=
  orbitSpan fun t : (X.V →L[ℂ] ℂ) × P.W.V ↦ (b.B t.1 t.2, a.B t.1 t.2)

theorem mem_pairedImage (a : P.Slices X Z) (x w) :
    (b.B x w, a.B x w) ∈ b.pairedImage a :=
  mem_orbitSpan _ (x, w)

/-- The compact column compresses the joint image into one finite-dimensional
space. This step rules out the projection onto just one of the two factors. -/
theorem pairedImage_ne_top [SeparatingDual ℂ Y.V] [SeparatingDual ℂ Z.V]
    (a : P.Slices X Z) (sx : X.Simple)
    (hx : C.forward X) (hy : C.finiteTarget Y) (hz : C.finiteTarget Z)
    (hn : b.Kills N) (hm : a.Kills N) (hb : b.Nonzero) (ha : a.Nonzero)
    (h : (∃ x, b.B x C.v ≠ 0) ∨ ∃ x, a.B x C.v ≠ 0) : b.pairedImage a ≠ ⊤ := by
  obtain ⟨x, hx₀⟩ : ∃ x, b.B x C.v ≠ 0 := by
    rcases h with h | ⟨x, h⟩
    · exact h
    exact ⟨x, a.same_source b hx hb sx hn h⟩
  have := b.finite_column hy
  have := a.finite_column hz
  obtain ⟨r, _, hr⟩ := hy
  obtain ⟨s, _, hs⟩ := hz
  let l := (b.atVector C.v).prod (a.atVector C.v)
  let R := LinearMap.range l
  have : FiniteDimensional ℂ R := by
    let p := (LinearMap.range (b.atVector C.v)).subtype.prodMap
      (LinearMap.range (a.atVector C.v)).subtype
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range p)
    rintro _ ⟨u,rfl⟩
    exact ⟨(⟨_,LinearMap.mem_range_self _ u⟩,⟨_,LinearMap.mem_range_self _ u⟩),rfl⟩
  have hc : IsClosed (R : Set (Y.V × Z.V)) := R.isClosed_of_finiteDimensional
  let t := r.prodMap s
  have hle : b.pairedImage a ≤ R.comap t.toLinearMap := by
    apply orbitSpan_le (hc.preimage t.continuous)
    rintro ⟨u, w⟩
    change (r (b.B u w), s (a.B u w)) ∈ R
    rw [b.transfer_target (C := C) hr, a.transfer_target (C := C) hs]
    refine cyclic_image (C.sourceCyclic w) ((b.B u).prod (a.B u))
      ((b.contB u).prodMk (a.contB u)) hc ?_ ?_
    · intro v hv
      change (b.B u v, a.B u v) ∈ R
      rw [show b.B u v = 0 from hn u hv, show a.B u v = 0 from hm u hv]
      exact R.zero_mem
    exact fun k ↦ ⟨u.comp (operators X k), Prod.ext (b.source_act k u _).symm (a.source_act k u _).symm⟩
  intro ht
  have hR : (r (b.B x C.v), s 0) ∈ R :=
    hle (show (b.B x C.v, 0) ∈ b.pairedImage a from ht.symm ▸ Submodule.mem_top)
  rw [b.transfer_target (C := C) hr, C.right, map_zero] at hR
  obtain ⟨u, hu⟩ := hR
  have h₁ : b.B u C.v = b.B x C.v := congrArg Prod.fst hu
  have h₂ : a.B u C.v = 0 := congrArg Prod.snd hu
  exact b.same_source a hx ha sx hm (x := u) (fun h₀ ↦ hx₀ (h₁.symm.trans h₀)) h₂

theorem target_relation [SeparatingDual ℂ Y.V] [SeparatingDual ℂ Z.V]
    (D : P.BilateralDegrees) (a : P.Slices X Z)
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

end Slices
end BMSZ.Theory.GoodCoinvariant.Pair

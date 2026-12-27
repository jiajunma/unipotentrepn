import CombUnipotent.Theory.InducedUnitaryParabolic
import CombUnipotent.Analysis.PositiveCompletion

/-! # From a packet metric to a Hilbert realization and back -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open Analysis.Positive (Form UnitaryForm)
open scoped InnerProductSpace

variable {G : Type} [Group G] {X : Action G}

/-- Bundle the already continuous operators of an action as continuous linear maps. -/
def operators (X : Action G) : G →* (X.V →L[ℂ] X.V) where
  toFun g := ⟨X.act g,X.cont g⟩
  map_one' := by
    ext x
    change X.act 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change X.act (g*h) x = X.act g (X.act h x)
    rw [map_mul]
    rfl

/-- The two conventions use opposite choices of the linear argument. -/
def reversed (Q : Hermitian X.V) : Form X.V where
  toFun := Q.left
  map_add' x y := LinearMap.ext fun z ↦ Q.add_right z x y
  map_smul' c x := LinearMap.ext fun z ↦ Q.smul_right c z x

theorem reversed_apply (Q : Hermitian X.V) (x y : X.V) : reversed Q x y = Q.B y x := rfl

theorem reversed_unitary {Q : Hermitian X.V}
    (hc : Continuous (fun p : X.V × X.V ↦ Q.B p.1 p.2))
    (hp : Q.Definite 1 ⊤)
    (hu : ∀ g x y, Q.B (X.act g x) (X.act g y) = Q.B x y) :
    UnitaryForm (fun g ↦ operators X g) (reversed Q) where
  continuous := hc.comp continuous_swap
  hermitian x y := Q.herm x y
  positive x hx := by simpa only [one_mul,Hermitian.val,reversed_apply] using hp x Submodule.mem_top hx
  invariant g x y := hu g y x

/-- A map into a Hilbert space with invariant pullback. Injectivity is
a separate statement, especially for completed tensor products. -/
structure HilbertMap (X : Action G) where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  embed : X.V →L[ℂ] E
  invariant : ∀ g x y, ⟪embed (X.act g x),embed (X.act g y)⟫_ℂ = ⟪embed x,embed y⟫_ℂ

attribute [instance] HilbertMap.normed HilbertMap.inner HilbertMap.complete

namespace HilbertMap
variable (D : HilbertMap X)

def form : Hermitian X.V where
  B x y := ⟪D.embed y,D.embed x⟫_ℂ
  add x y z := by rw [map_add,inner_add_right]
  smul c x y := by rw [map_smul,inner_smul_right]
  herm x y := inner_conj_symm _ _

theorem continuous_form : Continuous (fun p : X.V × X.V ↦ D.form.B p.1 p.2) :=
  (D.embed.continuous.comp continuous_snd).inner (D.embed.continuous.comp continuous_fst)

theorem val (x : X.V) : D.form.val x = ‖D.embed x‖^2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem form_invariant (g : G) (x y : X.V) :
    D.form.B (X.act g x) (X.act g y) = D.form.B x y := D.invariant g y x

theorem positive {x : X.V} (h : D.embed x ≠ 0) : 0 < D.form.val x := by
  rw [D.val]
  exact pow_pos (norm_pos_iff.mpr h) _

theorem unitarizable (hi : Function.Injective D.embed) : UnitaryLift.Unitarizable X := by
  refine ⟨D.form,D.continuous_form,?_,D.form_invariant⟩
  intro x _ hx
  rw [one_mul]
  exact D.positive (fun he ↦ hx (hi (he.trans (map_zero _).symm)))

end HilbertMap

theorem hilbert_iff :
    UnitaryLift.Unitarizable X ↔ ∃ D : HilbertMap X, Function.Injective D.embed := by
  constructor
  · rintro ⟨Q,hc,hp,hu⟩
    let h := reversed_unitary hc hp hu
    let W := h.space
    let D : HilbertMap X := {
      E := W.H
      embed := ⟨W.embed,UnitaryForm.Space.continuous h W⟩
      invariant := fun g x y ↦ (W.pair _ _).trans ((hu g y x).trans (W.pair x y).symm) }
    refine ⟨D,?_⟩
    intro x y he
    change W.embed x = W.embed y at he
    apply sub_eq_zero.mp
    apply hp.ne Submodule.mem_top
    change reversed Q (x-y) (x-y) = 0
    rw [← W.pair,map_sub,he,sub_self,inner_zero_left]
  · rintro ⟨D,hd⟩
    exact D.unitarizable hd

theorem HilbertMap.injective_of_simple (D : HilbertMap X) (hs : X.Simple)
    {x : X.V} (hx : D.embed x ≠ 0) : Function.Injective D.embed := by
  let W := D.embed.ker
  have hs' (g : G) (y : X.V) (hy : y ∈ W) : X.act g y ∈ W := by
    change D.embed y = 0 at hy
    change D.embed (X.act g y) = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [D.invariant,hy,inner_zero_left]
  rcases hs.2 W D.embed.isClosed_ker hs' with h|h
  · exact LinearMap.ker_eq_bot.mp h
  · exact (hx (Submodule.eq_top_iff'.mp h x)).elim

theorem HilbertMap.unitarizable_of_simple (D : HilbertMap X) (hs : X.Simple)
    {x : X.V} (hx : D.embed x ≠ 0) : UnitaryLift.Unitarizable X :=
  D.unitarizable (D.injective_of_simple hs hx)

end BMSZ.Theory.InducedUnitary

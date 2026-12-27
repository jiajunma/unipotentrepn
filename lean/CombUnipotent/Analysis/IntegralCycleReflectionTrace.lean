import CombUnipotent.Analysis.IntegralCycleReflectionStabilizer
import Mathlib.LinearAlgebra.Trace

/-!
# Evaluating the full character at a single orbit

The map is additive on exact sequences. At any one orbit, an effective
difference of rank zero has zero character there, even when the ranks
on other orbits are positive.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Cayley.KS
open scoped Classical Fibres

universe u
variable {H : Type*} {X Y Z : Type u} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
  [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z]
  {a : H → X →+ X} {b : H → Y →+ Y} {c : H → Z →+ Z}

theorem Seq.trace_add (e : Seq (S := ℂ) a b c)
    (p : Module.End ℂ X) (q : Module.End ℂ Y) (r : Module.End ℂ Z)
    (hp : ∀ x, e.j (p x) = q (e.j x)) (hr : ∀ y, e.q (q y) = r (e.q y)) :
    trace ℂ Y q = trace ℂ X p + trace ℂ Z r := by
  obtain ⟨s,hs⟩ := e.q.exists_rightInverse_of_surjective (range_eq_top.mpr e.onto)
  have hq (z : Z) : e.q (s z) = z := LinearMap.congr_fun hs z
  let u := LinearEquiv.ofInjective e.j e.inj
  let d : Y →ₗ[ℂ] e.j.range := (LinearMap.id - s ∘ₗ e.q).codRestrict _ (by
    intro y
    rw [e.exact,mem_ker]
    change e.q (y - s (e.q y)) = 0
    rw [map_sub,hq,sub_self])
  let l := u.symm.toLinearMap ∘ₗ d
  have hl (y : Y) : e.j (l y) = y - s (e.q y) :=
    congrArg Subtype.val (u.apply_symm_apply (d y))
  have hd : e.j ∘ₗ (l ∘ₗ q) + s ∘ₗ (e.q ∘ₗ q) = q := by
    apply LinearMap.ext
    intro y
    change e.j (l (q y)) + s (e.q (q y)) = q y
    rw [hl,sub_add_cancel]
  have h₁ : (l ∘ₗ q) ∘ₗ e.j = p := by
    apply LinearMap.ext
    intro x
    apply e.inj
    change e.j (l (q (e.j x))) = e.j (p x)
    rw [hl,← hp,e.qj,map_zero,sub_zero]
  have h₂ : (e.q ∘ₗ q) ∘ₗ s = r :=
    LinearMap.ext fun z ↦ (hr (s z)).trans (by rw [hq])
  rw [← h₁,← h₂,trace_comp_comm' e.j,trace_comp_comm' s,← map_add,hd]

namespace Stabilizer

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {i : α} {A B C : Entry U r}

def Entry.eval (A : Entry U r) (g : U i) : ℂ :=
  if h : A.base = i then trace ℂ A.space (A.action ⟨g.val,by rw [h]; exact g.prop⟩)
  else 0

theorem Exact.eval (h : Exact A B C) (g : U i) :
    B.eval g = A.eval g + C.eval g := by
  obtain ⟨ha,hc,⟨e⟩⟩ := h
  by_cases hi : B.base = i
  · subst i
    rw [Entry.eval,dite_eq_left rfl,Entry.eval,dite_eq_left ha,Entry.eval,dite_eq_left hc]
    exact e.trace_add _ _ _ (e.left g) (e.right g)
  simp only [Entry.eval,ha,hc,hi,dite_false,add_zero]

variable (U r i)

def evalSum (g : U i) : ((bundles U r).ι →₀ ℤ) →ₗ[ℤ] ℂ :=
  Finsupp.linearCombination ℤ (fun A : Entry U r ↦ A.eval g)

theorem evalSum_single (g : U i) (A : (bundles U r).ι) :
    evalSum U r i g (Finsupp.single A 1) = Entry.eval (U := U) (r := r) A g := by
  change (Finsupp.linearCombination ℤ (fun A : Entry U r ↦ A.eval g))
    (Finsupp.single (show Entry U r from A) 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

def character (g : U i) : (bundles U r).K →ₗ[ℤ] ℂ :=
  (bundles U r).relations.liftQ (evalSum U r i g)
    (by
      apply Submodule.span_le.mpr
      rintro _ ⟨A,B,C,h,rfl⟩
      change Exact A B C at h
      rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_add]
      rw [evalSum_single,evalSum_single,evalSum_single,h.eval g,sub_self])

variable {U r i}

theorem character_bundle (g : U i) (A : Entry U r) :
    character U r i g ((bundles U r).bundle A) = A.eval g := by
  change (Finsupp.linearCombination ℤ (fun A : Entry U r ↦ A.eval g))
    (Finsupp.single A 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem character_ofAction (g : U i) {p : U i →* Module.End ℂ X}
    (h : Polynomial U r p) :
    character U r i g (ofAction h) = trace ℂ X (p g) := by
  rw [ofAction,character_bundle,Entry.eval,dite_eq_left (show (entry h).base = i from rfl)]
  exact trace_conj' _ (coords X)

theorem character_zero (g : U i) {x : (bundles U r).K}
    (h : x ∈ (bundles U r).effective) (hz : (bundles U r).weak x i = 0) :
    character U r i g x = 0 := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨A,ha,rfl⟩ := hx
    change Entry U r at A
    rw [character_bundle g A,Entry.eval]
    apply dite_eq_right
    intro he
    have hi : (bundles U r).base A = i := he
    rw [(bundles U r).weak_bundle A,hi,Finsupp.single_eq_same] at hz
    change 0 < finrank ℂ A.space at ha
    exact Nat.cast_ne_zero.mpr ha.ne' hz
  | zero => exact map_zero _
  | add x y hx hy ihx ihy =>
    rw [map_add,_root_.add_apply] at hz
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg
      (((bundles U r).weak_effective hx).1 i) (((bundles U r).weak_effective hy).1 i)).mp hz
    rw [map_add,ihx h₁,ihy h₂,add_zero]

theorem character_of_le (g : U i) {x y : (bundles U r).K} (h : x ≤ y)
    (he : (bundles U r).weak x i = (bundles U r).weak y i) :
    character U r i g x = character U r i g y := by
  have hz : (bundles U r).weak (y - x) i = 0 := by
    rw [map_sub,_root_.sub_apply,he,sub_self]
  exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans (character_zero g h hz))).symm

end Stabilizer
end BMSZ.Analysis.SectionTen.Moment.Cycle

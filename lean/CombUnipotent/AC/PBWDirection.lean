import CombUnipotent.AC.PBWPoint

/-! # Degree one acts through the noncompact summand on symbols -/

noncomputable section
namespace BMSZ.AC.Symbols
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}
attribute [local instance 2000] LieRing.ofAssociativeRing
open BMSZ.Theory.MixedBound UniversalEnvelopingAlgebra
variable [FiniteDimensional ℂ V]

/-- The compact and scalar terms are allowed in the representative. -/
def Records (w : (pbw Q).V) (u : Coordinate V) : Prop :=
  ∃ (c : ℂ) (a : matrixLie Q), w.val = c • (1 : algebra Q) + ι ℂ a ∧
    (HC.direction Q u).val = Q.noncompactPart a.val

theorem records (w : (pbw Q).V) : ∃ u, Records w u := by
  obtain ⟨c,a,he⟩ := word w.prop
  obtain ⟨u,hu⟩ := HC.direction_onto Q ⟨_,Q.noncompactPart_mem a.prop⟩
  exact ⟨u,c,a,he,congrArg Subtype.val hu⟩

def index (Q : ClassicalSpace V) (i : Coordinate (pbw Q).V) : Coordinate V :=
  (records ((coordinates (pbw Q)).choose i)).choose

theorem index_point {x : Module.End ℂ V} (hx : x ∈ Q.p) (i : Coordinate (pbw Q).V) :
    point Q x ((coordinates (pbw Q)).choose i) = index Q i x := by
  obtain ⟨c,a,hw,hu⟩ := (records ((coordinates (pbw Q)).choose i)).choose_spec
  rw [at_word hw hx,← hu]
  exact trace_direction Q (index Q i) hx

variable (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
include hF ha

theorem lower_order {w : (pbw Q).V} {u : Coordinate V} (hu : Records w u)
    {n : ℕ} {y : X} (hy : y ∈ F.space n) :
    (show X from M.fibre.d w.val y) - F.act u y ∈ F.space n := by
  obtain ⟨c,a,hw,hu⟩ := hu
  let b : Q.k := ⟨_,Q.compactPart_mem a.prop⟩
  let d : Q.g := ⟨b.val,(Q.mem_k.mp b.prop).1⟩
  have he : (a : Q.g) = d + HC.direction Q u := by
    apply Subtype.ext
    rw [Submodule.coe_add,hu]
    exact (Q.cartan_sum a.val).symm
  have hd : M.D d y ∈ F.space n :=
    M.compact_stable (U := F.space n) (fun g ↦ hF.stable g n) b hy
  rw [hw,map_add,map_smul,map_one,M.generator,ha]
  change c • y + M.D (a : Q.g) y - M.D (HC.direction Q u) y ∈ _
  rw [he,map_add,LinearMap.add_apply,← add_assoc,add_sub_cancel_right]
  exact (F.space n).add_mem ((F.space n).smul_mem c hy) hd

theorem order_one {w : algebra Q} (hw : w ∈ (pbw Q).V)
    {n : ℕ} {y : X} (hy : y ∈ F.space n) :
    M.fibre.d w y ∈ F.space (n+1) := by
  obtain ⟨u,hu⟩ := records (Q := Q) ⟨w,hw⟩
  exact ((F.space (n+1)).sub_mem_iff_left (F.step u n y hy)).mp
    (F.mono (Nat.le_succ n) (lower_order hF ha hu hy))

end BMSZ.AC.Symbols

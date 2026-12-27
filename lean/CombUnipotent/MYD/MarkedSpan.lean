import CombUnipotent.MYD.LinearTruncation

/-! # The six row conditions and the forgetful homomorphism (9.27)

We take the spans of the admissible basis elements inside the groups on all
finitely supported row functions. In this model padding never adds a generator.
-/

namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS
variable {s : Kind} {E : ILS} {F : SYD} {a : Signs}

/-- Both coordinates at this length may carry signs. -/
def free (s : Kind) : Prop := oddFree s = true ∧ quaternionic s = false

/-- First-row condition of Definition 9.3. -/
def Allowed (s : Kind) (z : ℤ × ℤ) : Prop :=
  RowOK s (absPair z) ∧ (free s ∨ 0 ≤ z.1 ∧ 0 ≤ z.2)

/-- The marked row conditions for all six types alternate under duality. -/
def Typed (s : Kind) : ILS → Prop
  | [] => True
  | z :: E => Allowed s z ∧ Typed s.dual E

theorem allowed_zero (s : Kind) : Allowed s (0,0) :=
  ⟨by simpa [absPair] using ok_zero s, .inr ⟨le_rfl, le_rfl⟩⟩

theorem allowed_int (s : Kind) (a : Signs) : Allowed s (intPair a) ↔ RowOK s a := by
  simp [Allowed, intPair, absPair]

theorem Typed.signed (h : Typed s E) : SYD.Typed s E.unmark := by
  induction E generalizing s with
  | nil => trivial
  | cons z E ih =>
    rw [Typed] at h
    exact ⟨h.1.1, ih h.2⟩

/-- Choose nonnegative marks in every group of equal rows. -/
def positive (F : SYD) : ILS := F.map intPair

theorem positive_unmark (F : SYD) : (positive F).unmark = F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    change ILS.unmark (intPair a :: positive F) = a :: F
    rw [unmark_cons, abs_int, ih]

theorem positive_typed (h : SYD.Typed s F) : Typed s (positive F) := by
  induction F generalizing s with
  | nil => trivial
  | cons a F ih =>
    rw [SYD.Typed] at h
    exact ⟨(allowed_int s a).mpr h.1, ih h.2⟩

theorem typed_pad (s : Kind) (E : ILS) : Typed s E.pad ↔ Typed s E := by
  induction E generalizing s with
  | nil => simp [pad,Typed,allowed_zero]
  | cons z E ih => exact and_congr_right fun _ ↦ ih _

theorem typed_congr {X Y : ILS} (h : X.marked = Y.marked) (s : Kind) :
    Typed s X ↔ Typed s Y :=
  Iff.of_eq (ILS.of_pad (f := Typed s) (fun E ↦ propext (typed_pad s E)) h)

def forgetPoint (x : MarkedPoint) : SYD.Point :=
  ⟨MarkedPoint.forget x, by
    obtain ⟨f,E,rfl⟩ := x
    exact ⟨E.unmark, (forget_marked E).symm⟩⟩

theorem forgetPoint_eq (X : ILS) : forgetPoint X.marked = point X.unmark :=
  Subtype.ext (forget_marked X)

noncomputable def generator (E : ILS) : MarkedCycle := Finsupp.single E.marked 1

noncomputable def forget : MarkedCycle →ₗ[ℤ] SYD.Cycle :=
  Finsupp.lmapDomain ℤ ℤ forgetPoint

theorem forget_generator (E : ILS) : forget (generator E) = basis E.unmark := by
  rw [forget, generator, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, forgetPoint_eq]
  rfl

/-- The image of the typed marked basis is the entire typed signed basis. -/
theorem forget_generators (s : Kind) :
    forget '' (generator '' {E : ILS | Typed s E}) = basis '' {F : SYD | SYD.Typed s F} := by
  ext c
  constructor
  · rintro ⟨_,⟨X,hX,rfl⟩,rfl⟩
    exact ⟨X.unmark, Typed.signed hX, (forget_generator X).symm⟩
  · rintro ⟨F,hF,rfl⟩
    exact ⟨_,⟨positive F,positive_typed hF,rfl⟩,by rw [forget_generator,positive_unmark]⟩

noncomputable def markedSpan (s : Kind) : Submodule ℤ MarkedCycle :=
  Submodule.span ℤ (generator '' {E : ILS | Typed s E})

noncomputable def signedSpan (s : Kind) : Submodule ℤ SYD.Cycle :=
  Submodule.span ℤ (basis '' {F : SYD | SYD.Typed s F})

theorem generator_mem (h : Typed s E) : generator E ∈ markedSpan s :=
  Submodule.subset_span ⟨E,h,rfl⟩

theorem basis_mem (h : SYD.Typed s F) : basis F ∈ signedSpan s :=
  Submodule.subset_span ⟨F,h,rfl⟩

/-- Equation (9.27), surjective on each of the six typed groups. -/
theorem forget_surjective (s : Kind) : (markedSpan s).map forget = signedSpan s := by
  rw [markedSpan, Submodule.map_span, forget_generators]
  rfl

/-- Check preservation of a typed target on individual admissible diagrams. -/
theorem maps_span {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f : MarkedCycle →ₗ[ℤ] M) (V : Submodule ℤ M)
    (h : ∀ X, Typed s X → f (generator X) ∈ V) :
    (markedSpan s).map f ≤ V := by
  rw [markedSpan, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_,⟨X,hX,rfl⟩,rfl⟩
  exact h X hX

theorem ext_on_generators {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : MarkedCycle →ₗ[ℤ] M} (h : ∀ X, f (generator X) = g (generator X)) : f = g := by
  apply LinearMap.ext
  intro v
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single x n =>
    obtain ⟨_,X,rfl⟩ := x
    have he : Finsupp.single X.marked n = n • generator X := by
      simp [generator, Finsupp.smul_single]
    change f (Finsupp.single X.marked n) = g (Finsupp.single X.marked n)
    rw [he, map_zsmul, map_zsmul, h]

theorem ext_on_typed {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : MarkedCycle →ₗ[ℤ] M} (h : ∀ X, Typed s X → f (generator X) = g (generator X))
    {v : MarkedCycle} (hv : v ∈ markedSpan s) : f v = g v := by
  unfold markedSpan at hv
  induction hv using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨X,hX,rfl⟩ := hm
    exact h X hX
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ _ hx => rw [map_zsmul,map_zsmul,hx]

/-- A descended operator on the signed group is unique on its typed subspace. -/
theorem descended_unique {f g : SYD.Cycle →ₗ[ℤ] SYD.Cycle}
    (h : ∀ X, Typed s X → f (basis X.unmark) = g (basis X.unmark))
    {v : SYD.Cycle} (hv : v ∈ signedSpan s) : f v = g v := by
  rw [← forget_surjective] at hv
  obtain ⟨w,hw,rfl⟩ := hv
  exact ext_on_typed (f := f.comp forget) (g := g.comp forget)
    (fun X hx ↦ by simpa only [LinearMap.comp_apply, forget_generator] using h X hx) hw

end BMSZ.Orbit.MYD

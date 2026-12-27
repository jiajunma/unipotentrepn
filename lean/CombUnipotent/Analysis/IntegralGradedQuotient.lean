import CombUnipotent.Analysis.IntegralGradedLayers

/-! # Functoriality and quotients of associated graded modules -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
namespace Layers

structure Maps (F : Layers V X) (G : Layers V Y) (p : X →ₗ[ℂ] Y) : Prop where
  level : ∀ n x, x ∈ F.space n → p x ∈ G.space n
  act : ∀ a x, p (F.act a x) = G.act a (p x)

namespace Maps
variable {F : Layers V X} {G : Layers V Y} {p : X →ₗ[ℂ] Y} (h : Maps F G p)

def sections : F.sections →ₗ[ℂ] G.sections where
  toFun z := ⟨fun n ↦ p (z.val n),by
    obtain ⟨N,hN⟩ := z.prop.2
    exact ⟨fun i ↦ h.level _ _ (z.prop.1 i),N,fun n hn ↦ by simp [hN _ hn]⟩⟩
  map_add' z w := Subtype.ext (funext fun n ↦ map_add p (z.val n) (w.val n))
  map_smul' c z := Subtype.ext (funext fun n ↦ map_smul p c (z.val n))

def linear : F.Gr →ₗ[ℂ] G.Gr :=
  F.lower.mapQ G.lower h.sections (fun _ hz n ↦ h.level n _ (hz n))

@[simp] theorem linear_mk (z : F.sections) :
    h.linear (F.lower.mkQ z) = G.lower.mkQ (h.sections z) := rfl

theorem symbols (a : Coordinate V) (z : F.Gr) :
    h.linear (F.symbol a z) = G.symbol a (h.linear z) := by
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective z
  rw [symbol_mk,linear_mk,linear_mk,symbol_mk]
  apply congrArg G.lower.mkQ
  apply Subtype.ext
  funext n
  cases n with
  | zero => exact map_zero p
  | succ n => exact h.act a _

def induced : F.Gr →ₗ[Poly V] G.Gr where
  toFun := h.linear
  map_add' := map_add h.linear
  map_smul' _ _ := Symbol.intertwine F.symbol F.commute G.symbol G.commute h.linear h.symbols _ _

@[simp] theorem induced_mk (z : F.sections) :
    h.induced (F.lower.mkQ z) = G.lower.mkQ (h.sections z) := rfl

theorem onto (he : ∀ n, G.space n ≤ (F.space n).map p) :
    Function.Surjective h.induced := by
  intro w
  obtain ⟨y,rfl⟩ := G.lower.mkQ_surjective w
  obtain ⟨N,hN⟩ := y.prop.2
  choose x hx hp using fun n ↦ he n (y.prop.1 n)
  let z : F.sections := ⟨fun n ↦ if n < N then x n else 0,by
    refine ⟨fun n ↦ ?_,N,fun n hn ↦ ite_eq_right (not_lt.mpr hn)⟩
    dsimp only
    split
    · exact hx n
    · exact (F.space n).zero_mem⟩
  refine ⟨F.lower.mkQ z,?_⟩
  rw [induced_mk]
  apply congrArg G.lower.mkQ
  apply Subtype.ext
  funext n
  change p (if n < N then x n else 0) = y.val n
  split
  · exact hp n
  · rw [hN n (by omega),map_zero]

end Maps

variable (F : Layers V X) (p : X →ₗ[ℂ] Y) (b : Coordinate V → Module.End ℂ Y)
  (h : ∀ a x, p (F.act a x) = b a (p x))

def image (h : ∀ a x, p (F.act a x) = b a (p x)) : Layers V Y where
  space n := (F.space n).map p
  start := by rw [F.start,Submodule.map_bot]
  mono _ _ h := Submodule.map_mono (F.mono h)
  act := b
  step := by
    rintro a n _ ⟨x,hx,rfl⟩
    exact ⟨_,F.step a n x hx,h _ _⟩
  bracket := by
    rintro a c n _ ⟨x,hx,rfl⟩
    exact ⟨_,F.bracket a c n x hx,by rw [map_sub,h,h,h,h]⟩

theorem maps : Maps F (F.image p b h) p :=
  ⟨fun _ _ hx ↦ ⟨_,hx,rfl⟩,h⟩

theorem onto_image : Function.Surjective (F.maps p b h).induced :=
  (F.maps p b h).onto fun _ ↦ le_rfl

theorem image_finite [Module.Finite (Poly V) F.Gr] :
    Module.Finite (Poly V) (F.image p b h).Gr :=
  Module.Finite.of_surjective _ (F.onto_image p b h)

end Layers

end BMSZ.Analysis.SectionTen.Moment

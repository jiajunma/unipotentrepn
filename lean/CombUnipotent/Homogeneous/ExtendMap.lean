import CombUnipotent.Homogeneous.BundlePullback

/-! # Extending a stabilizer intertwiner over the entire orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

namespace Bundle
variable {E F H J : Bundle U r C}


/-- A candidate in arbitrary set-theoretic frames. -/
def spread (φ : E.space →ₗ[ℂ] F.space) (y : E.point) : E.space →ₗ[ℂ] F.space :=
  F.action.act (representative y) F.basepoint ∘ₗ φ ∘ₗ E.action.act (representative y)⁻¹ y

variable {q : OrbitFamily U r C}

/-- Independence of the representative follows from the intertwining condition. -/
theorem spread_at (φ : Datum.Intertwiner (E.pullback q) (F.pullback q)) (x : G) (v : E.space) :
    spread (E := E) (F := F) φ.map (E.atCoset x) (E.action.act x E.basepoint v) =
      F.action.act x F.basepoint (φ.map v) := by
  let a := representative (E.atCoset x)
  have ha : a⁻¹*x ∈ U E.base := QuotientGroup.eq.mp (coset_rep (E.atCoset x))
  have hs : E.base = F.base := φ.same
  have hb : a⁻¹*x ∈ U F.base := hs ▸ ha
  have h : F.atCoset (a⁻¹*x) = F.basepoint :=
    (F.base_transport _).symm.trans (stabilizer_fixes (⟨_,hb⟩ : U F.base))
  change F.action.act a F.basepoint
    (φ.map (E.action.act a⁻¹ (E.atCoset x) (E.action.act x E.basepoint v))) = _
  rw [← E.acts]
  have hh : φ.map (E.action.act (a⁻¹*x) E.basepoint v) =
      F.action.act (a⁻¹*x) F.basepoint (φ.map v) := φ.comm _ ha hb v
  rw [hh]
  have hh' := F.acts a (a⁻¹*x) (φ.map v)
  rw [h,mul_inv_cancel_left] at hh'
  exact hh'.symm

def extend (φ : Datum.Intertwiner (E.pullback q) (F.pullback q)) : E.Hom F where
  same := φ.same
  app := spread (E := E) (F := F) φ.map
  moves g x v := by
    obtain ⟨w,rfl⟩ := E.fibre_onto x v
    rw [← E.acts,spread_at φ,spread_at φ]
    exact F.acts g x (φ.map w)

theorem extend_origin (φ : Datum.Intertwiner (E.pullback q) (F.pullback q)) :
    (extend φ).app E.basepoint = φ.map := by
  apply LinearMap.ext
  intro v
  have h := spread_at φ 1 v
  rw [E.action.one] at h
  exact h.trans (F.action.one _ _)

end Bundle

end BMSZ.Homogeneous

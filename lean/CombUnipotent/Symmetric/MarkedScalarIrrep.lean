import CombUnipotent.Symmetric.MarkedFiniteIrrep

/-! # The unique scalar character of an irreducible action on an abelian group -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module

variable {G : Type} [Group G] [IsMulCommutative G] (P Q : FiniteIrrep G)

def frame : ℂ ≃ₗ[ℂ] P.V :=
  Classical.choice (nonempty_linearEquiv_of_finrank_eq_one P.dimension)

theorem frame_ne_zero : P.frame 1 ≠ 0 := by simp

def coefficient (g : G) : ℂ := P.frame.symm (P.act g (P.frame 1))

theorem acts (g : G) (v : P.V) : P.act g v = P.coefficient g • v := by
  obtain ⟨c, rfl⟩ := P.frame.surjective v
  have he : P.frame c = c • P.frame 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [he, map_smul (P.act g), smul_comm (P.coefficient g) c, ← map_smul P.frame, smul_eq_mul, mul_one,
    coefficient, LinearEquiv.apply_symm_apply]

def character : G →* ℂ where
  toFun := P.coefficient
  map_one' := by
    apply smul_left_injective ℂ P.frame_ne_zero
    dsimp only
    rw [← P.acts, map_one, one_smul]
    rfl
  map_mul' g h := by
    apply smul_left_injective ℂ P.frame_ne_zero
    dsimp only
    rw [← P.acts, map_mul, mul_apply_eq_comp, P.acts g, P.acts h, mul_smul]

theorem character_apply (g : G) (v : P.V) : P.act g v = P.character g • v := P.acts g v

theorem character_at (g : G) (z : ℂ) :
    P.character g = z ↔ ∀ v, P.act g v = z • v := by
  refine ⟨fun h v ↦ (P.character_apply g v).trans (congrArg (· • v) h), fun h ↦ ?_⟩
  exact smul_left_injective ℂ P.frame_ne_zero ((P.character_apply _ _).symm.trans (h _))

theorem character_unique (χ : G →* ℂ) (h : ∀ g v, P.act g v = χ g • v) :
    P.character = χ := MonoidHom.ext fun g ↦ (P.character_at _ _).mpr (h g)

theorem character_line (χ : G →* ℂ) : (line χ).character = χ :=
  (line χ).character_unique _ (fun _ _ ↦ rfl)

theorem same_character (e : P.act.Equiv Q.act) : P.character = Q.character := by
  apply P.character_unique
  intro g v
  apply e.toLinearEquiv.injective
  rw [map_smul, ← Q.character_apply]
  exact DFunLike.congr_fun (e.isIntertwining' g) v

def intertwiner (h : P.character = Q.character) : P.act.Equiv Q.act :=
  Representation.Equiv.mk (P.frame.symm.trans Q.frame) fun g ↦ by
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, P.character_apply, Q.character_apply,
      map_smul, h]

theorem class_iff : P.classOf = Q.classOf ↔ P.character = Q.character := by
  rw [class_eq]
  exact ⟨fun ⟨e⟩ ↦ P.same_character Q e, fun h ↦ ⟨P.intertwiner Q h⟩⟩

def characterEquiv (G : Type) [Group G] [IsMulCommutative G] : IrrepClasses G ≃ (G →* ℂ) where
  toFun := Quotient.lift character fun P Q h ↦ P.same_character Q (Classical.choice h)
  invFun χ := (line χ).classOf
  left_inv := by
    intro p
    refine Quotient.inductionOn p fun P ↦ ?_
    exact ((line P.character).class_iff P).mpr (character_line _)
  right_inv := character_line

theorem characterEquiv_apply : characterEquiv G P.classOf = P.character := rfl

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep

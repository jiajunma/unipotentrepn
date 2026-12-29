import CombUnipotent.Symmetric.MarkedRays

/-!
# Genuine characters and the half determinant

As for the real metaplectic coordinates in RealParameterSpDescent, remove
the phase before descending. Here every line contributes to the phase,
and the lifted Lie algebra is that of the numbered unitary torus.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Det

variable {n : ℕ} {x : Marked n}

def twist (χ : x.torus true →* ℂ) : x.detCover →* ℂ :=
  phase x * χ.comp (project x)

theorem twist_apply (χ : x.torus true →* ℂ) (g : x.detCover) :
    twist χ g = phase x g * χ (project x g) := rfl

theorem twist_deck (χ : x.torus true →* ℂ) : twist χ (deck x) = -1 := by
  change (-1 : ℂ) * χ 1 = _
  rw [map_one, mul_one]

theorem twist_injective : Function.Injective (twist (x := x)) := by
  intro χ ψ h
  apply MonoidHom.ext
  intro z
  obtain ⟨g, rfl⟩ := onto x z
  exact mul_left_cancel₀ (phase_ne g) (DFunLike.congr_fun h g)

theorem twist_mul (χ ψ : x.torus true →* ℂ) :
    twist (χ * ψ) = twist χ * ψ.comp (project x) := by
  apply MonoidHom.ext
  intro g
  exact (mul_assoc _ _ _).symm

def strip (χ : x.detCover →* ℂ) : x.detCover →* ℂ where
  toFun g := χ g / phase x g
  map_one' := by simp
  map_mul' g h := by rw [map_mul, map_mul, mul_div_mul_comm]

variable {χ : x.detCover →* ℂ}

theorem strip_fiber (hχ : χ (deck x) = -1) {g h : x.detCover}
    (hp : project x g = project x h) : strip χ g = strip χ h := by
  rcases fiber hp with rfl | rfl
  · rfl
  · have he : strip χ (deck x) = 1 := by
      change χ _ / (-1 : ℂ) = 1
      rw [hχ, div_self (by simp)]
    rw [map_mul, he, one_mul]

def descend (hχ : χ (deck x) = -1) : x.torus true →* ℂ where
  toFun z := strip χ (sectionOf z)
  map_one' := (strip_fiber hχ (g := sectionOf 1) (h := 1) rfl).trans (map_one _)
  map_mul' z y := (strip_fiber hχ (g := sectionOf (z*y))
    (h := sectionOf z * sectionOf y) rfl).trans (map_mul _ _ _)

theorem descend_project (hχ : χ (deck x) = -1) (g : x.detCover) :
    descend hχ (project x g) = χ g / phase x g :=
  strip_fiber hχ (g := sectionOf (project x g)) (h := g) rfl

theorem twist_descend (hχ : χ (deck x) = -1) : twist (descend hχ) = χ := by
  apply MonoidHom.ext
  intro g
  rw [twist_apply, descend_project, mul_div_cancel₀ _ (phase_ne g)]

def characterEquiv (x : Marked n) :
    (x.torus true →* ℂ) ≃ {χ : x.detCover →* ℂ // χ (deck x) = -1} where
  toFun ψ := ⟨twist ψ, twist_deck ψ⟩
  invFun χ := descend χ.property
  left_inv ψ := twist_injective (twist_descend (twist_deck ψ))
  right_inv χ := Subtype.ext (twist_descend χ.property)

theorem twist_weight_iff (ψ : x.torus true →* ℂ) (w : Fin n → ℤ) :
    HasLiftWeight (twist ψ) w ↔ HasWeight ψ (w - 1) := by
  rw [lift_weight_iff, weight_iff]
  apply forall_congr'
  intro v
  rw [twist_apply, phase_up, project_up, derivative_sub, Complex.exp_sub,
    eq_div_iff (Complex.exp_ne_zero _), mul_comm (ψ _)]

theorem descend_weight (hχ : χ (deck x) = -1) {w : Fin n → ℤ}
    (hd : HasLiftWeight χ w) : HasWeight (descend hχ) (w - 1) := by
  rw [← twist_weight_iff, twist_descend]
  exact hd

end BMSZ.Counting.Symmetric.Marked.Det

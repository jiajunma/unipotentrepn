import CombUnipotent.Analysis.CartanTangentPath

/-!
# Linear coordinates for the compact and radial tangent spaces
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Tangent
open RootDensity Matrix

variable (R : Signature) (m : ℕ)

abbrev Angular := Angles R m → ℝ
abbrev Space := Axes R m → ℝ

def basis : Module.Basis (Axes R m) ℝ (Angular R m × Coord R.rank) :=
  (Pi.basisFun ℝ _).prod (Pi.basisFun ℝ _)

/-- Equal coefficients on each opposite root pair, arbitrary on the
compact centralizer and zero on the radial axes. -/
def compact : Submodule ℝ (Space R m) where
  carrier := {v | (∀ a, v (.inl (.inl (.inr a))) = v (.inl (.inl (.inl a)))) ∧
    ∀ i, v (.inr i) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun a ↦ by simp [hx,hy], fun i ↦ by simp [hx',hy']⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨fun a ↦ by simp [hx],fun i ↦ by simp [hx']⟩

def left : Angular R m →ₗ[ℝ] Space R m where
  toFun u
    | .inl (.inl (.inl a)) | .inl (.inl (.inr a)) => u (.inl (.inl a)) / 2
    | _ => 0
  map_add' := by
    intro u v
    funext i
    rcases i with (((a|a)|j)|k) <;> simp [add_div]
  map_smul' := by
    intro c u
    funext i
    rcases i with (((a|a)|j)|k) <;> simp [mul_div_assoc]

def right : Angular R m →ₗ[ℝ] Space R m where
  toFun u
    | .inl (.inl (.inl a)) | .inl (.inl (.inr a)) => u (.inl (.inr a))
    | .inl (.inr j) => u (.inr j)
    | _ => 0
  map_add' := by
    intro u v
    funext i
    rcases i with (((a|a)|j)|k) <;> simp
  map_smul' := by
    intro c u
    funext i
    rcases i with (((a|a)|j)|k) <;> simp

def axis : Coord R.rank →ₗ[ℝ] Space R m where
  toFun u
    | .inl _ => 0
    | .inr i => u i
  map_add' := by
    intro u v
    funext i
    rcases i with a|i <;> simp
  map_smul' := by
    intro c u
    funext i
    rcases i with a|i <;> simp

def pair (u v : Space R m) : Angular R m
  | .inl (.inl a) => 2 * u (.inl (.inl (.inl a)))
  | .inl (.inr a) => v (.inl (.inl (.inl a)))
  | .inr j => u (.inl (.inr j)) + v (.inl (.inr j))

theorem left_compact (u : Angular R m) : left R m u ∈ compact R m :=
  ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem right_compact (u : Angular R m) : right R m u ∈ compact R m :=
  ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem pair_zero (u : Angular R m) : pair R m (left R m u) (right R m u) = u := by
  funext i
  rcases i with (a|a)|j <;> simp [pair,left,right]
  ring

theorem angle (A : Matrix (Angles R m) (Angles R m) ℝ) (x : Angular R m × Coord R.rank)
    (i : Angles R m) :
    direction R m (basis R m) A x (.inl i) = (A *ᵥ x.1) i := by
  have he : (basis R m).repr x ∘ Sum.inl = x.1 := by
    funext j
    simp [basis]
  simp [direction,fromBlocks_mulVec,he]

theorem radial (A : Matrix (Angles R m) (Angles R m) ℝ) (x : Angular R m × Coord R.rank) :
    radialColumn R m (direction R m (basis R m) A x) = axis R m x.2 := by
  funext i
  rcases i with a|i <;>
    simp [radialColumn,axis,direction,fromBlocks_mulVec,basis,Module.Basis.equivFun_apply]

variable {R m} {A : Matrix (Angles R m) (Angles R m) ℝ}
  {x : Angular R m × Coord R.rank} {u v : Space R m}

theorem left_eq (h : A *ᵥ x.1 = pair R m u v) (hu : u ∈ compact R m) :
    leftColumn R m 0 (direction R m (basis R m) A x) (fun j ↦ u (.inl (.inr j))) = u := by
  have h₀ (a : R.Positive) : R.rootVal 0 a = 0 := map_zero (R.rootLin a)
  funext i
  rcases i with (((a|a)|j)|k) <;>
    simp [leftColumn,angle,h,pair,hu.1,hu.2,h₀]

theorem right_eq (h : A *ᵥ x.1 = pair R m u v) (hv : v ∈ compact R m) :
    rightColumn R m (direction R m (basis R m) A x) (fun j ↦ u (.inl (.inr j))) = v := by
  funext i
  rcases i with (((a|a)|j)|k) <;>
    simp [rightColumn,angle,h,pair,hv.1,hv.2]

end BMSZ.Analysis.Polar.Tangent

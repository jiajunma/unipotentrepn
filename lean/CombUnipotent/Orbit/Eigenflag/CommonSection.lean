import CombUnipotent.Orbit.Eigenflag.GraphSeparation

/-! # A common section makes each projection onto and the total algebra finite -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {A S : Type*} [CommRing A] [CommRing S] {ι : Type*}
  {f : A →+* (ι → S)} {s : A} {n : ℕ}

/-- A section with the same coordinates in every component. -/
def common_section (f : A →+* (ι → S)) (g : S →+* A) : Prop :=
  ∀ z i, f (g z) i = z

theorem common_section.surjective {g : S →+* A} (h : common_section f g) (i : ι) :
    Function.Surjective (fun a ↦ f a i) := fun b ↦ ⟨g b,h b i⟩

theorem common_section.injective [Nonempty ι] {g : S →+* A} (h : common_section f g) :
    Function.Injective g := by
  intro a b he
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (h a i).symm.trans ((congrArg (fun x ↦ f x i) he).trans (h b i))

theorem common_section.finite [Finite ι] [IsNoetherianRing S] {g : S →+* A}
    (h : common_section f g) (hi : Function.Injective f) : g.Finite := by
  let _ := g.toAlgebra
  let l : A →ₗ[S] (ι → S) :=
    { toFun := f
      map_add' := map_add f
      map_smul' := by
        intro c x
        funext i
        change f (g c * x) i = c * f x i
        rw [map_mul,Pi.mul_apply,h] }
  exact Module.Finite.of_injective l hi

end BMSZ.Orbit.Eigenflag

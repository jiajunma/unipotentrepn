import CombUnipotent.AC.HCPull

/-! # Exactness of symbols for the two induced filtrations -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment
open scoped Classical

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
  (F : Layers V Y) (j : X →ₗ[ℂ] Y) (a : Coordinate V → Module.End ℂ X)
  (hj : Function.Injective j) (ha : ∀ u x, j (a u x) = F.act u (j x))

variable (p : Y →ₗ[ℂ] Z) (b : Coordinate V → Module.End ℂ Z)
  (hb : ∀ u y, p (F.act u y) = b u (p y))

/-- Factor through the filtration on the literal kernel. The map to
that filtration is onto on each piece, including degree zero. -/
theorem strict_exact (he : j.range = p.ker) :
    (inverse_maps F j a hj ha).induced.range = (F.maps p b hb).induced.ker := by
  let i := j.codRestrict p.ker (fun x ↦ he ▸ LinearMap.mem_range_self j x)
  let H := inverse F j a hj ha
  let K := F.cut p.ker (F.preserves_ker p b hb)
  let k := F.cut_maps p.ker (F.preserves_ker p b hb)
  have hi : Layers.Maps H K i :=
    ⟨fun _ _ hx ↦ hx,fun u x ↦ Subtype.ext (ha u x)⟩
  have ho : Function.Surjective hi.induced := by
    apply hi.onto
    intro n y hy
    obtain ⟨x,hx⟩ := (show y.val ∈ j.range from he.symm ▸ y.prop)
    refine ⟨x,?_,Subtype.ext hx⟩
    change j x ∈ F.space n
    rw [hx]
    exact hy
  have eq (x : H.Gr) : k.induced (hi.induced x) = (inverse_maps F j a hj ha).induced x := by
    obtain ⟨z,rfl⟩ := H.lower.mkQ_surjective x
    rfl
  rw [← F.graded_exact p b hb]
  change _ = k.induced.range
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,eq z⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := ho z
    exact ⟨_,(eq x).symm⟩

theorem equivariant {G : Type} {A : Layers V X} {B : Layers V Y}
    {f : X →ₗ[ℂ] Y} (m : Layers.Maps A B f)
    {k : G → Module.End ℂ X} {l : G → Module.End ℂ Y} (hA : Good A k) (hB : Good B l)
    (e : ∀ g x, f (k g x) = l g (f x)) (g : G) (x : A.Gr) :
    m.induced (hA.graded g x) = hB.graded g (m.induced x) := by
  obtain ⟨z,rfl⟩ := A.lower.mkQ_surjective x
  apply congrArg B.lower.mkQ
  exact Subtype.ext (funext fun n ↦ e g (z.val n))

end BMSZ.AC.HC

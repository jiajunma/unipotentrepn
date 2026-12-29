import CombUnipotent.Analysis.ThetaPropagation

/-!
# Compact control of the two tensor operators

The second operator is conjugate to the first by the Cartan involution
on the defining module. Its spectrum has the same lower bound. All four
operators preserve a common finite compact subspace around each vector.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap OpenCell.Compact BMSZ.ClassicalSpace

variable {I K V X : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] {s : K →* Module.End ℂ V} {r : K →* Module.End ℂ X}
  {A : Module.End ℂ V} {B : Module.End ℂ X} {T : Module.End ℂ (V →ₗ[ℂ] X)}

def mirror (J : Module.End ℂ V) (T : Module.End ℂ (V →ₗ[ℂ] X)) :
    Module.End ℂ (V →ₗ[ℂ] X) := homEnd J 1 * T * homEnd J 1

theorem mirror_apply (J : Module.End ℂ V) (T : Module.End ℂ (V →ₗ[ℂ] X))
    (f : V →ₗ[ℂ] X) (v : V) : mirror J T f v = T (f.comp J) (J v) := rfl

theorem mirror_value {J : Module.End ℂ V} (hj : ∀ v, J (J v) = v)
    {z : ℂ} (hz : (mirror J T).HasEigenvalue z) : T.HasEigenvalue z := by
  obtain ⟨f,hf,hn⟩ := hz.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := f.comp J)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · ext v
    have h := DFunLike.congr_fun (Module.End.mem_eigenspace_iff.mp hf) (J v)
    rw [mirror_apply,hj] at h
    exact h
  intro he
  apply hn
  ext v
  have h := DFunLike.congr_fun he (J v)
  rw [LinearMap.comp_apply,hj] at h
  exact h

theorem compact_pre (h : ∀ k, Commute A (s k)) (k : K) :
    Commute (homEnd A 1) (homAction s r k) := by
  show homEnd A 1 * homEnd (s k⁻¹) (r k) = homEnd (s k⁻¹) (r k) * homEnd A 1
  rw [homEnd_mul,homEnd_mul,one_mul,mul_one,(h k⁻¹).eq]

theorem compact_post (h : ∀ k, Commute B (r k)) (k : K) :
    Commute (homEnd 1 B) (homAction s r k) := by
  show homEnd 1 B * homEnd (s k⁻¹) (r k) = homEnd (s k⁻¹) (r k) * homEnd 1 B
  rw [homEnd_mul,homEnd_mul,one_mul,mul_one,(h k).eq]

variable [Fintype I] {line : I → ℝ → K} {a : I → Module.End ℂ V}
  {b : I → Module.End ℂ X}

theorem compact_laplace (hd : ∀ i, velocity r (line i) (b i))
    (hc : ∀ k, Commute B (r k)) : Commute (laplace b) B := by
  suffices B * laplace b = laplace b * B from this.symm
  ext x
  exact laplace_map B (fun i ↦ (hd i).intertwine (hd i) B
    (fun k y ↦ DFunLike.congr_fun (hc k).eq y)) x

theorem tensor_bounds [FiniteDimensional ℂ V] [TopologicalSpace K]
    (hp : ∀ i, Direction (line i)) (ha : ∀ i, velocity s (line i) (a i))
    (hb : ∀ i, velocity r (line i) (b i)) (hf : ∀ x, FiniteDimensional ℂ (orbit r x))
    (ht : FiniteTypes r) (hs : ∀ k, Commute (laplace a) (s k))
    (hr : ∀ k, Commute (laplace b) (r k))
    (hc : ∀ k, Commute T (homAction s r k))
    {J : Module.End ℂ V} (hj : ∀ v, J (J v) = v) (hjk : ∀ k, Commute J (s k))
    (he : T + mirror J T = (2:ℂ) • mixed a b)
    {c : ℝ} (hl : ∀ z, T.HasEigenvalue z → -c ≤ z.re) :
    TensorBounds a b T (mirror J T) c := by
  have h₀ : FiniteTypes (homAction s r) := ht.hom s
  have h₁ := compact_pre (r := r) hs
  have h₂ := compact_post (s := s) hr
  have h₃ (k) : Commute (mirror J T) (homAction s r k) :=
    ((compact_pre hjk k).mul_left (hc k)).mul_left (compact_pre hjk k)
  have hd (i) := velocity.hom (hp i) (ha i) (hb i)
  exact ⟨hl,fun z hz ↦ hl _ (mirror_value hj hz),he,
    h₀.locally_finite (finite_hom_orbit s hf) _ _ _ _ h₁ h₂ hc h₃,
    compact_laplace hd h₁,compact_laplace hd h₂,compact_laplace hd hc,compact_laplace hd h₃⟩

end BMSZ.Analysis.SectionTen.HarishChandra

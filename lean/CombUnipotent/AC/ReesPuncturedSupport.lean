import CombUnipotent.AC.OrbitRadical

/-! # A regular parameter makes the punctured support dense
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

variable {k B A : Type} [Field k] [CommRing B] [Algebra k B] [Ring A] [Algebra k A]
    (ι : B →ₐ[k] A) (X : ModuleCat.{0} A) (t : B) (f : End A X)

theorem cancel_parameter (hi : Function.Injective (fun z : X ↦ ι t • z))
    (b : B) (h : t * b ∈ (coordinateIdeal ι X).radical) :
    b ∈ (coordinateIdeal ι X).radical := by
  obtain ⟨n,hn⟩ := h
  rw [mul_pow] at hn
  refine ⟨n,(coordinate_mem ι X _).mpr fun z ↦ ?_⟩
  have hj (m : ℕ) (u : X) (hu : (ι t)^m • u = 0) : u = 0 := by
    induction m with
    | zero => simpa using hu
    | succ m ih =>
      rw [pow_succ',mul_smul] at hu
      exact ih (hi (hu.trans (smul_zero _).symm))
  apply hj n
  have e := (coordinate_mem ι X _).mp hn z
  rwa [map_mul,map_pow,mul_smul] at e

theorem punctured_dense [IsAlgClosed k] [Algebra.FiniteType k B]
    (hi : Function.Injective (fun z : X ↦ ι t • z)) (hf : finiteOver ι X)
    (x : B →ₐ[k] k) :
    x ∈ points ι X ↔
      equations {y ∈ points ι X | y t ≠ 0} ≤ RingHom.ker x.toRingHom := by
  let Z := {y ∈ points ι X | y t ≠ 0}
  rw [mem_points ι hf]
  constructor
  · intro hx b hb
    have hz : t * b ∈ equations (points ι X) := by
      apply (mem_equations _ _).mpr
      intro y hy
      rw [map_mul]
      by_cases e : y t = 0
      · rw [e,zero_mul]
      · rw [(mem_equations Z b).mp hb y ⟨hy,e⟩,mul_zero]
    have hr := radical_bound ι ((onSet_iff ι).mpr ⟨hf,Set.Subset.rfl⟩) hz
    obtain ⟨n,hn⟩ := cancel_parameter ι X t hi b hr
    exact (RingHom.ker_isPrime x.toRingHom).mem_of_pow_mem n (hx hn)
  · intro he b hb
    apply he
    apply (mem_equations Z b).mpr
    exact fun y hy ↦ (mem_points ι hf y).mp hy.1 hb

end BMSZ.AC.Rees

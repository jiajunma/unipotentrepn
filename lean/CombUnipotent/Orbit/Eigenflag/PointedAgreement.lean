import CombUnipotent.Orbit.Eigenflag.PointCongruence
import CombUnipotent.Orbit.Eigenflag.CompletionPowers

/-! # Pointed maps are determined by the cotangent test -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B D : Type*} [Field K] [CommRing A] [CommRing B] [CommRing D]
  [Algebra K A] [Algebra K B] [Algebra K D]
  {p : B →ₐ[K] K} {f : A →ₐ[K] B} {u v : B →ₐ[K] D} {J : Ideal D} {n : ℕ}

/-- Congruences of every order in a separated algebra give equality. -/
theorem equal_of_all_orders {x y : D} [IsHausdorff J D]
    (h : ∀ n : ℕ, x - y ∈ J^n) : x = y := by
  apply sub_eq_zero.mp
  apply IsHausdorff.haus (I := J) inferInstance
  intro n
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, sub_zero]
  exact h n

/-- The cotangent spanning condition determines any two pointed
maps into a separated target once they agree on the coordinates. -/
theorem tangent_injective.agree (ht : tangent_injective p f)
    [IsHausdorff J D] (hu : ∀ a ∈ RingHom.ker p.toRingHom, u a ∈ J)
    (hv : ∀ a ∈ RingHom.ker p.toRingHom, v a ∈ J)
    (he : u.comp f = v.comp f) : u = v := by
  have ha (n : ℕ) (a : B) : u a - v a ∈ J^n := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      let z := a - algebraMap K B (p a)
      have hz : z ∈ RingHom.ker p.toRingHom := by
        change p (a - algebraMap K B (p a)) = 0
        rw [map_sub, p.commutes]
        exact sub_self _
      have hm : u z - v z ∈ J^(n+1) := by
        obtain ⟨b,hb,c,hc,heq⟩ := Submodule.mem_sup.mp (ht.cotangent hz)
        rw [← heq,map_add,map_add,add_sub_add_comm]
        exact Ideal.add_mem _
          (mapped_congruence (fun x hx ↦ hu (f x) hx) he ih hb)
          (square_congruence hu hv ih hc)
      simpa only [z,map_sub,u.commutes,v.commutes,sub_sub_sub_cancel_right] using hm
  exact AlgHom.ext fun a ↦ equal_of_all_orders (J := J) (fun n ↦ ha n a)

end BMSZ.Orbit.Eigenflag

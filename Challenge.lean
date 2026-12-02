module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.FiniteType

@[expose] public section

namespace Mathoverflow241808

theorem capitulationKernel_equiv_cohomology
    (D E : Type*) [CommRing D] [IsDedekindDomain D]
    [CommRing E] [IsDedekindDomain E] [Algebra D E] [Module.IsTorsionFree D E]
    (h2 : IsUnit (2 : D)) (j : E) (hj : j ^ 2 = -1)
    (hspan : ∀ z : E, ∃ a b : D, z = algebraMap D E a + algebraMap D E b * j)
    (σ : E ≃+* E) (hσ : σ.trans σ = RingEquiv.refl E)
    (hσD : ∀ a : D, σ (algebraMap D E a) = algebraMap D E a) (hσj : σ j = -j) :
    let τ : Eˣ →* Eˣ := Units.map σ.toRingHom.toMonoidHom
    let Z1 : Subgroup Eˣ := (MonoidHom.id Eˣ * τ).ker
    let B1 : Subgroup Z1 :=
      ((τ * (MonoidHom.id Eˣ)⁻¹).codRestrict Z1 fun v =>
        ((congrArg ((τ v * v⁻¹) * ·) ((τ.map_mul (τ v) v⁻¹).trans (congrArg₂ (· * ·)
          (Units.ext (RingEquiv.congr_fun hσ v)) (map_inv τ v)))).trans
          (mul_assoc (τ v) v⁻¹ (v * (τ v)⁻¹))).trans
          ((congrArg (τ v * ·) (inv_mul_cancel_left v (τ v)⁻¹)).trans (mul_inv_cancel (τ v)))).range
    Nonempty (MonoidHom.ker (ClassGroup.extendedHom D E) ≃* (Z1 ⧸ B1)) := by
  sorry

theorem finite_rank_capitulationKernel (N : ℕ) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : CharZero D) (_ : IsDedekindDomain D)
      (_ : Algebra ℝ D) (_ : Algebra.FiniteType ℝ D)
      (K : Type) (_ : Field K) (_ : Algebra D K) (_ : IsFractionRing D K)
      (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra D L)
      (_ : IsScalarTower D K L) (_ : Module.Finite K L)
      (_ : Module.IsTorsionFree D (integralClosure D L)),
      ¬ IsField D ∧
      Module.finrank K L = 2 ∧
      IsDedekindDomain (integralClosure D L) ∧
      Nonempty (MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L)) ≃*
        Multiplicative (Fin N → ZMod 2)) := by
  sorry

theorem infinite_capitulationKernel_equiv :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : CharZero D) (_ : IsDedekindDomain D)
      (K : Type) (_ : Field K) (_ : Algebra D K) (_ : IsFractionRing D K)
      (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra D L)
      (_ : IsScalarTower D K L) (_ : Module.Finite K L)
      (_ : Module.IsTorsionFree D (integralClosure D L)),
      ¬ IsField D ∧
      Module.finrank K L = 2 ∧
      IsDedekindDomain (integralClosure D L) ∧
      Nonempty (MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L)) ≃*
        Multiplicative (ℕ →₀ ZMod 2)) := by
  sorry

theorem mathoverflow_241808 :
    ¬ ∀ (D : Type) [CommRing D] [IsDomain D] [IsDedekindDomain D]
        (K : Type) [Field K] [Algebra D K] [IsFractionRing D K]
        (L : Type) [Field L] [Algebra K L] [Algebra D L]
        [IsScalarTower D K L] [Module.Finite K L]
        [Module.IsTorsionFree D (integralClosure D L)],
        Finite (MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L))) := by
  sorry

end Mathoverflow241808

end

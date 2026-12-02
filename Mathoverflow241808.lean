module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.FiniteType
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Infinite Capitulation Kernels in Quadratic Extensions of Dedekind Domains

We resolve MathOverflow question 241808 (posed by Benjamin L. Weiss on June 9, 2016) in the
affirmative: there exist a characteristic-zero Dedekind domain `D` (not a field), its perfect
fraction field `K`, and a quadratic field extension `L / K` such that the capitulation kernel
`ker(Cl(D) -> Cl(E))` of the natural ideal-extension homomorphism from `D` to the integral closure
`E` of `D` in `L` is infinite.

More precisely, we establish:
1. `Mathoverflow241808.capitulationKernel_equiv_cohomology`: Unramified quadratic Galois descent
   (after Samuel 1964 and Fossum 1973, Ch. IV, Section 16, Theorem 16.1) identifying
   `ker(ClassGroup.extendedHom D E)` with the first cohomology group `Z^1 / B^1` of `Eˣ` whenever
   `E = D[j]` (`j^2 = -1`, `IsUnit (2 : D)`) is a quadratic extension of Dedekind domains with
   Galois involution `σ`.
2. `Mathoverflow241808.finite_rank_capitulationKernel`: For every `N : ℕ`, a finitely generated
   `ℝ`-algebra Dedekind domain `D` (`CharZero D`, `¬ IsField D`) obtained by localizing the affine
   coordinate ring of the real elliptic curve `Y^2 = X^3 + X` at `N` quadratic polynomials
   `X^2 + t_k^2 X + 1`, whose capitulation kernel in `L = K(i)` (`finrank K L = 2`) is isomorphic
   to `Multiplicative (Fin N → ZMod 2)`.
3. `Mathoverflow241808.infinite_capitulationKernel_equiv`: Localizing `ℝ[X, Y] / (Y^2 - X^3 - X)`
   at all `{X^2 + t_k^2 X + 1 : k ∈ ℕ}` yields a characteristic-zero Dedekind domain `D`
   (`¬ IsField D`) whose capitulation kernel in `L = K(i)` (`finrank K L = 2`) is isomorphic to
   the countably infinite elementary abelian `2`-group `Multiplicative (ℕ →₀ ZMod 2)`.
4. `Mathoverflow241808.mathoverflow_241808`: The capitulation kernel
   of a Dedekind domain in a finite extension of its fraction field need not be finite.
-/

open scoped nonZeroDivisors Polynomial

private lemma span_ne_bot {R : Type*} [CommRing R] {x : R} (hx : x ≠ 0) :
    Ideal.span ({x} : Set R) ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp hx

/-! ### Section 1: Unramified quadratic Galois descent for class groups -/

section QuadraticDescent

private def normOneSubgrp {E : Type*} [CommRing E] (σ : E ≃+* E) : Subgroup Eˣ :=
  (MonoidHom.id Eˣ * Units.map σ.toRingHom.toMonoidHom).ker

private lemma mem_normOneSubgrp {E : Type*} [CommRing E] (σ : E ≃+* E) (u : Eˣ) :
    u ∈ normOneSubgrp σ ↔ u * Units.map σ.toRingHom.toMonoidHom u = 1 :=
  Iff.rfl

private lemma coboundary_mem_normOneSubgrp {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : σ.trans σ = RingEquiv.refl E) (v : Eˣ) :
    Units.map σ.toRingHom.toMonoidHom v * v⁻¹ ∈ normOneSubgrp σ := by
  have hvv : Units.map σ.toRingHom.toMonoidHom (Units.map σ.toRingHom.toMonoidHom v) = v := by
    ext
    exact RingEquiv.congr_fun hσ v
  rw [mem_normOneSubgrp, map_mul, map_inv, hvv]
  group

private def coboundaryHom {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : σ.trans σ = RingEquiv.refl E) : Eˣ →* normOneSubgrp σ :=
  (Units.map σ.toRingHom.toMonoidHom * (MonoidHom.id Eˣ)⁻¹).codRestrict (normOneSubgrp σ)
    (coboundary_mem_normOneSubgrp σ hσ)

private def coboundarySubgrp {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : σ.trans σ = RingEquiv.refl E) : Subgroup (normOneSubgrp σ) :=
  (coboundaryHom σ hσ).range

private abbrev UnitCohom (E : Type*) [CommRing E] (σ : E ≃+* E)
    (hσ : σ.trans σ = RingEquiv.refl E) : Type _ :=
  normOneSubgrp σ ⧸ coboundarySubgrp σ hσ

private lemma unitCohom_sq_eq_one {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : σ.trans σ = RingEquiv.refl E) (x : UnitCohom E σ hσ) :
    x * x = 1 := by
  refine QuotientGroup.induction_on x fun u => ?_
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
  refine ⟨u.1⁻¹, Subtype.ext ?_⟩
  have hu : u.1 * Units.map σ.toRingHom.toMonoidHom u.1 = 1 := u.2
  have hsu : Units.map σ.toRingHom.toMonoidHom u.1 = u.1⁻¹ := eq_inv_of_mul_eq_one_right hu
  change Units.map σ.toRingHom.toMonoidHom u.1⁻¹ * u.1⁻¹⁻¹ = u.1 * u.1
  rw [map_inv, hsu, inv_inv]

private lemma neg_one_mem_coboundary {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : σ.trans σ = RingEquiv.refl E) {j : E} (hj : j ^ 2 = -1) (hσj : σ j = -j) :
    ∃ ju : Eˣ, (ju : E) = j ∧
      (⟨-1, by
        ext
        simp⟩ : normOneSubgrp σ) ∈ coboundarySubgrp σ hσ := by
  let ju : Eˣ :=
    { val := j
      inv := -j
      val_inv := by linear_combination -hj
      inv_val := by linear_combination -hj }
  refine ⟨ju, rfl, ⟨ju, Subtype.ext ?_⟩⟩
  ext
  change σ j * (-j) = (-1 : E)
  rw [hσj]
  linear_combination hj

private lemma fixed_elem_mem_range {D E : Type*} [CommRing D] [CommRing E] [Algebra D E]
    (h2 : IsUnit (2 : D)) {j : E} (hj : j ^ 2 = -1)
    (hspan : ∀ z : E, ∃ a b : D, z = algebraMap D E a + algebraMap D E b * j)
    (σ : E ≃+* E) (hσD : ∀ a : D, σ (algebraMap D E a) = algebraMap D E a)
    (hσj : σ j = -j) (z : E) :
    ∃ a b : D,
      algebraMap D E a = algebraMap D E ↑h2.unit⁻¹ * (z + σ z) ∧
      algebraMap D E b = algebraMap D E ↑h2.unit⁻¹ * (-(j * z) + σ (-(j * z))) ∧
      z = algebraMap D E a + algebraMap D E b * j := by
  rcases hspan z with ⟨a, b, rfl⟩
  have h2E : algebraMap D E ↑h2.unit⁻¹ * (2 : E) = 1 := by
    have h : (↑h2.unit⁻¹ : D) * (h2.unit : D) = 1 := Units.inv_mul h2.unit
    have hE := congr_arg (algebraMap D E) h
    rw [map_mul, map_one, IsUnit.unit_spec, map_ofNat] at hE
    exact hE
  refine ⟨a, b, ?_, ?_, rfl⟩
  · have hsum : algebraMap D E a + algebraMap D E b * j +
        σ (algebraMap D E a + algebraMap D E b * j) = 2 * algebraMap D E a := by
      rw [map_add, map_mul, hσD, hσD, hσj]
      ring
    rw [hsum, ← mul_assoc, h2E, one_mul]
  · have hsum : -(j * (algebraMap D E a + algebraMap D E b * j)) +
        σ (-(j * (algebraMap D E a + algebraMap D E b * j))) = 2 * algebraMap D E b := by
      rw [map_neg, map_mul, map_add, map_mul, hσD, hσD, hσj]
      linear_combination -2 * algebraMap D E b * hj
    rw [hsum, ← mul_assoc, h2E, one_mul]

private lemma map_comap_eq_of_sigma_le {D E : Type*} [CommRing D] [CommRing E] [Algebra D E]
    (h2 : IsUnit (2 : D)) {j : E} (hj : j ^ 2 = -1)
    (hspan : ∀ z : E, ∃ a b : D, z = algebraMap D E a + algebraMap D E b * j)
    (σ : E ≃+* E) (hσD : ∀ a : D, σ (algebraMap D E a) = algebraMap D E a)
    (hσj : σ j = -j) {J : Ideal E} (hJ : ∀ z ∈ J, σ z ∈ J) :
    (J.comap (algebraMap D E)).map (algebraMap D E) = J := by
  refine le_antisymm Ideal.map_comap_le fun z hz => ?_
  rcases fixed_elem_mem_range h2 hj hspan σ hσD hσj z with ⟨a, b, ha, hb, hzab⟩
  have haJ : a ∈ J.comap (algebraMap D E) := by
    change algebraMap D E a ∈ J
    rw [ha]
    exact J.mul_mem_left _ (J.add_mem hz (hJ z hz))
  have hmjz : -(j * z) ∈ J := J.neg_mem (J.mul_mem_left j hz)
  have hbJ : b ∈ J.comap (algebraMap D E) := by
    change algebraMap D E b ∈ J
    rw [hb]
    exact J.mul_mem_left _ (J.add_mem hmjz (hJ _ hmjz))
  rw [hzab]
  exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ haJ)
    (Ideal.mul_mem_right j _ (Ideal.mem_map_of_mem _ hbJ))

private lemma ideal_cocycle_exists {D E : Type*} [CommRing D] [IsDedekindDomain D]
    [CommRing E] [IsDedekindDomain E] [Algebra D E] [Module.IsTorsionFree D E]
    (σ : E ≃+* E) (hσ : σ.trans σ = RingEquiv.refl E)
    (hσD : ∀ a : D, σ (algebraMap D E a) = algebraMap D E a)
    (I : (Ideal D)⁰) (hprinc : (I.1.map (algebraMap D E)).IsPrincipal) :
    ∃ γ : E, γ ≠ 0 ∧ I.1.map (algebraMap D E) = Ideal.span {γ} ∧
      ∃ u : normOneSubgrp σ, σ γ = (u.1 : E) * γ := by
  have hσ2 : ∀ z : E, σ (σ z) = z := fun z => RingEquiv.congr_fun hσ z
  rcases hprinc with ⟨⟨γ, hγ⟩⟩
  have hγ' : I.1.map (algebraMap D E) = Ideal.span ({γ} : Set E) := hγ
  have hI0 : I.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  have hmap0 : I.1.map (algebraMap D E) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective D E)).not.mpr hI0
  have hγ0 : γ ≠ 0 := by
    intro h0
    apply hmap0
    simp [hγ', h0]
  have hmap_inv : ∀ z ∈ I.1.map (algebraMap D E), σ z ∈ I.1.map (algebraMap D E) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩
      rw [hσD a]
      exact Ideal.mem_map_of_mem _ ha
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy
    · intro c x _ hx
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ (σ c) hx
  have hσγ_mem : σ γ ∈ Ideal.span ({γ} : Set E) := by
    rw [← hγ']
    exact hmap_inv γ (by rw [hγ']; exact Ideal.subset_span rfl)
  rcases Ideal.mem_span_singleton.mp hσγ_mem with ⟨u₁, hu₁⟩
  have hu12 : u₁ * σ u₁ = 1 := by
    apply mul_left_cancel₀ hγ0
    calc
      γ * (u₁ * σ u₁) = γ * u₁ * σ u₁ := (mul_assoc _ _ _).symm
      _ = σ γ * σ u₁ := by rw [← hu₁]
      _ = σ (γ * u₁) := (map_mul σ γ u₁).symm
      _ = σ (σ γ) := by rw [← hu₁]
      _ = γ * 1 := by rw [hσ2 γ, mul_one]
  let u : Eˣ := ⟨u₁, σ u₁, hu12, mul_comm u₁ (σ u₁) ▸ hu12⟩
  have hu_mem : u ∈ normOneSubgrp σ := by
    rw [mem_normOneSubgrp]
    ext
    exact hu12
  exact ⟨γ, hγ0, hγ', ⟨u, hu_mem⟩, by simpa [u] using mul_comm γ u₁ ▸ hu₁⟩

private lemma cocycle_quot_unique {D E : Type*} [CommRing D] [IsDomain D]
    [CommRing E] [IsDomain E] [Algebra D E] [Module.IsTorsionFree D E]
    (σ : E ≃+* E) (hσ : σ.trans σ = RingEquiv.refl E)
    (hσD : ∀ a : D, σ (algebraMap D E a) = algebraMap D E a)
    {I₁ I₂ : Ideal D} {γ₁ γ₂ : E} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hmap₁ : I₁.map (algebraMap D E) = Ideal.span {γ₁})
    (hmap₂ : I₂.map (algebraMap D E) = Ideal.span {γ₂})
    {u₁ u₂ : normOneSubgrp σ} (hu₁ : σ γ₁ = (u₁.1 : E) * γ₁) (hu₂ : σ γ₂ = (u₂.1 : E) * γ₂)
    {r s : D} (hr : r ≠ 0) (hs : s ≠ 0)
    (hrs : Ideal.span ({r} : Set D) * I₁ = Ideal.span ({s} : Set D) * I₂) :
    (QuotientGroup.mk u₁ : UnitCohom E σ hσ) = QuotientGroup.mk u₂ := by
  have hinj := FaithfulSMul.algebraMap_injective D E
  have hrE : algebraMap D E r ≠ 0 := fun h => hr (hinj (by simpa using h))
  have hsE : algebraMap D E s ≠ 0 := fun h => hs (hinj (by simpa using h))
  have _ := hγ₂
  have _ := hsE
  have hspan : Ideal.span ({algebraMap D E r * γ₁} : Set E) =
      Ideal.span ({algebraMap D E s * γ₂} : Set E) := by
    have h := congr_arg (Ideal.map (algebraMap D E)) hrs
    simpa [Ideal.map_mul, Ideal.map_span, hmap₁, hmap₂, Ideal.span_singleton_mul_span_singleton]
      using h
  rcases Ideal.span_singleton_eq_span_singleton.mp hspan with ⟨v, hv⟩
  have hσv : algebraMap D E r * ((u₁.1 : E) * γ₁) * σ v =
      algebraMap D E s * ((u₂.1 : E) * γ₂) := by
    have h := congr_arg σ hv
    simpa [map_mul, hσD, hu₁, hu₂] using h
  have hrel : (u₁.1 : E) * σ v = (u₂.1 : E) * v := by
    apply mul_left_cancel₀ (mul_ne_zero hrE hγ₁)
    calc
      algebraMap D E r * γ₁ * ((u₁.1 : E) * σ v)
          = algebraMap D E r * ((u₁.1 : E) * γ₁) * σ v := by ring
      _ = algebraMap D E s * ((u₂.1 : E) * γ₂) := hσv
      _ = (u₂.1 : E) * (algebraMap D E s * γ₂) := by ring
      _ = (u₂.1 : E) * (algebraMap D E r * γ₁ * v) := by rw [← hv]
      _ = algebraMap D E r * γ₁ * ((u₂.1 : E) * v) := by ring
  rw [QuotientGroup.eq]
  refine ⟨v, Subtype.ext ?_⟩
  ext
  change σ v * ↑v⁻¹ = ↑u₁.1⁻¹ * (u₂.1 : E)
  apply mul_left_cancel₀ u₁.1.ne_zero
  apply mul_right_cancel₀ v.ne_zero
  calc
    (u₁.1 : E) * (σ v * ↑v⁻¹) * (v : E)
        = (u₁.1 : E) * σ v * (↑v⁻¹ * (v : E)) := by ring
    _ = (u₁.1 : E) * σ v := by rw [Units.inv_mul, mul_one]
    _ = (u₂.1 : E) * (v : E) := hrel
    _ = (u₁.1 : E) * ↑u₁.1⁻¹ * (u₂.1 : E) * (v : E) := by rw [Units.mul_inv, one_mul]
    _ = (u₁.1 : E) * (↑u₁.1⁻¹ * (u₂.1 : E)) * (v : E) := by ring

private noncomputable def capitulationToCohomFun {D E : Type*}
    [CommRing D] [IsDedekindDomain D]
    [CommRing E] [IsDedekindDomain E] [Algebra D E] [Module.IsTorsionFree D E]
    (σ : E ≃+* E) (hσ : σ.trans σ = RingEquiv.refl E)
    (hσD : ∀ a : D, σ (algebraMap D E a) = algebraMap D E a)
    (x : MonoidHom.ker (ClassGroup.extendedHom D E)) : UnitCohom E σ hσ :=
  let I : (Ideal D)⁰ := Classical.choose (ClassGroup.mk0_surjective x.1)
  have hIx : ClassGroup.mk0 I = x.1 := Classical.choose_spec (ClassGroup.mk0_surjective x.1)
  have hprinc : (I.1.map (algebraMap D E)).IsPrincipal := by
    have h1 : ClassGroup.extendedHom D E (ClassGroup.mk0 I) = 1 := by
      rw [hIx]
      exact x.2
    rw [ClassGroup.extendedHom_mk0] at h1
    exact (ClassGroup.mk0_eq_one_iff (ClassGroup.extendedIdeal D E I).2).mp h1
  QuotientGroup.mk
    (Classical.choose
      (Classical.choose_spec (ideal_cocycle_exists σ hσ hσD I hprinc)).2.2)

private lemma capitulationToCohomFun_spec {D E : Type*}
    [CommRing D] [IsDedekindDomain D]
    [CommRing E] [IsDedekindDomain E] [Algebra D E] [Module.IsTorsionFree D E]
    (σ : E ≃+* E) (hσ : σ.trans σ = RingEquiv.refl E)
    (hσD : ∀ a : D, σ (algebraMap D E a) = algebraMap D E a)
    (x : MonoidHom.ker (ClassGroup.extendedHom D E)) (I : (Ideal D)⁰)
    (hIx : ClassGroup.mk0 I = x.1) {γ : E} (hγ : γ ≠ 0)
    (hmap : I.1.map (algebraMap D E) = Ideal.span {γ})
    {u : normOneSubgrp σ} (hu : σ γ = (u.1 : E) * γ) :
    capitulationToCohomFun σ hσ hσD x = QuotientGroup.mk u := by
  let I₀ : (Ideal D)⁰ := Classical.choose (ClassGroup.mk0_surjective x.1)
  have hI₀x : ClassGroup.mk0 I₀ = x.1 := Classical.choose_spec (ClassGroup.mk0_surjective x.1)
  have hprinc : (I₀.1.map (algebraMap D E)).IsPrincipal := by
    have h1 : ClassGroup.extendedHom D E (ClassGroup.mk0 I₀) = 1 := hI₀x.symm ▸ x.2
    rw [ClassGroup.extendedHom_mk0] at h1
    exact (ClassGroup.mk0_eq_one_iff (ClassGroup.extendedIdeal D E I₀).2).mp h1
  let γ₀ : E := Classical.choose (ideal_cocycle_exists σ hσ hσD I₀ hprinc)
  have hγ₀_spec := Classical.choose_spec (ideal_cocycle_exists σ hσ hσD I₀ hprinc)
  let u₀ : normOneSubgrp σ := Classical.choose hγ₀_spec.2.2
  have hu₀ : σ γ₀ = (u₀.1 : E) * γ₀ := Classical.choose_spec hγ₀_spec.2.2
  have hmk : ClassGroup.mk0 I₀ = ClassGroup.mk0 I := hI₀x.trans hIx.symm
  rcases ClassGroup.mk0_eq_mk0_iff.mp hmk with ⟨r, s, hr, hs, hrs⟩
  exact cocycle_quot_unique σ hσ hσD hγ₀_spec.1 hγ hγ₀_spec.2.1 hmap hu₀ hu hr hs hrs

private noncomputable def capitulationEquivCohom {D E : Type*}
    [CommRing D] [IsDedekindDomain D]
    [CommRing E] [IsDedekindDomain E] [Algebra D E] [Module.IsTorsionFree D E]
    (h2 : IsUnit (2 : D)) {j : E} (hj : j ^ 2 = -1)
    (hspan : ∀ z : E, ∃ a b : D, z = algebraMap D E a + algebraMap D E b * j)
    (σ : E ≃+* E) (hσ : σ.trans σ = RingEquiv.refl E)
    (hσD : ∀ a : D, σ (algebraMap D E a) = algebraMap D E a) (hσj : σ j = -j) :
    MonoidHom.ker (ClassGroup.extendedHom D E) ≃* UnitCohom E σ hσ := by
  have hσ2 : ∀ z : E, σ (σ z) = z := fun z => RingEquiv.congr_fun hσ z
  let f : MonoidHom.ker (ClassGroup.extendedHom D E) →* UnitCohom E σ hσ :=
    { toFun := capitulationToCohomFun σ hσ hσD
      map_one' := by
        refine capitulationToCohomFun_spec σ hσ hσD 1 1 (map_one _) one_ne_zero ?_
          (u := 1) (by simp)
        change (1 : Ideal D).map (algebraMap D E) = Ideal.span ({(1 : E)} : Set E)
        rw [Ideal.one_eq_top, Ideal.map_top, Ideal.span_singleton_one]
      map_mul' := fun x y => by
        rcases ClassGroup.mk0_surjective x.1 with ⟨Ix, hIx⟩
        rcases ClassGroup.mk0_surjective y.1 with ⟨Iy, hIy⟩
        have hpx : (Ix.1.map (algebraMap D E)).IsPrincipal := by
          have h1 : ClassGroup.extendedHom D E (ClassGroup.mk0 Ix) = 1 := hIx.symm ▸ x.2
          rw [ClassGroup.extendedHom_mk0] at h1
          exact (ClassGroup.mk0_eq_one_iff (ClassGroup.extendedIdeal D E Ix).2).mp h1
        have hpy : (Iy.1.map (algebraMap D E)).IsPrincipal := by
          have h1 : ClassGroup.extendedHom D E (ClassGroup.mk0 Iy) = 1 := hIy.symm ▸ y.2
          rw [ClassGroup.extendedHom_mk0] at h1
          exact (ClassGroup.mk0_eq_one_iff (ClassGroup.extendedIdeal D E Iy).2).mp h1
        rcases ideal_cocycle_exists σ hσ hσD Ix hpx with ⟨γx, hγx, hmx, ux, hux⟩
        rcases ideal_cocycle_exists σ hσ hσD Iy hpy with ⟨γy, hγy, hmy, uy, huy⟩
        rw [capitulationToCohomFun_spec σ hσ hσD x Ix hIx hγx hmx hux,
          capitulationToCohomFun_spec σ hσ hσD y Iy hIy hγy hmy huy,
          ← QuotientGroup.mk_mul]
        refine capitulationToCohomFun_spec σ hσ hσD (x * y) (Ix * Iy) ?_
          (mul_ne_zero hγx hγy) ?_ (u := ux * uy) ?_
        · change ClassGroup.mk0 (Ix * Iy) = x.1 * y.1
          rw [map_mul, hIx, hIy]
        · change (Ix.1 * Iy.1).map (algebraMap D E) = Ideal.span {γx * γy}
          rw [Ideal.map_mul, hmx, hmy, Ideal.span_singleton_mul_span_singleton]
        · rw [map_mul, hux, huy]
          change (ux.1 : E) * γx * ((uy.1 : E) * γy) = ((ux.1 : E) * (uy.1 : E)) * (γx * γy)
          ring }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · refine (MonoidHom.ker_eq_bot_iff f).mp (eq_bot_iff.mpr fun x hx => ?_)
    rcases ClassGroup.mk0_surjective x.1 with ⟨I, hIx⟩
    have hprinc : (I.1.map (algebraMap D E)).IsPrincipal := by
      have h1 : ClassGroup.extendedHom D E (ClassGroup.mk0 I) = 1 := hIx.symm ▸ x.2
      rw [ClassGroup.extendedHom_mk0] at h1
      exact (ClassGroup.mk0_eq_one_iff (ClassGroup.extendedIdeal D E I).2).mp h1
    rcases ideal_cocycle_exists σ hσ hσD I hprinc with ⟨γ, hγ, hmap, u, hu⟩
    have hq : (QuotientGroup.mk u : UnitCohom E σ hσ) = 1 := by
      rw [← capitulationToCohomFun_spec σ hσ hσD x I hIx hγ hmap hu]
      exact hx
    rw [QuotientGroup.eq_one_iff] at hq
    rcases hq with ⟨v, hv⟩
    have huv : σ v * ↑v⁻¹ = (u.1 : E) := by
      have := congr_arg (fun w : normOneSubgrp σ => (w.1 : E)) hv
      exact this
    let δ : E := γ * ↑v⁻¹
    have hσδ : σ δ = δ := by
      have hvinv : (u.1 : E) * σ ↑v⁻¹ = ↑v⁻¹ := by
        have h1 : (u.1 : E) = σ v * ↑v⁻¹ := huv.symm
        rw [h1, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
      calc
        σ δ = σ γ * σ ↑v⁻¹ := map_mul σ γ ↑v⁻¹
        _ = (u.1 : E) * γ * σ ↑v⁻¹ := by rw [hu]
        _ = γ * ((u.1 : E) * σ ↑v⁻¹) := by ring
        _ = δ := by rw [hvinv]
    have hδD : ∃ d : D, algebraMap D E d = δ := by
      rcases fixed_elem_mem_range h2 hj hspan σ hσD hσj δ with ⟨a, b, _, hb, hδab⟩
      have hb0 : algebraMap D E b = 0 := by
        rw [hb, map_neg, map_mul, hσj, hσδ]
        ring
      exact ⟨a, by rw [hδab, hb0, zero_mul, add_zero]⟩
    rcases hδD with ⟨d, hd⟩
    have hspan_d : I.1.map (algebraMap D E) = (Ideal.span ({d} : Set D)).map (algebraMap D E) := by
      rw [hmap, Ideal.map_span, Set.image_singleton, hd]
      refine Ideal.span_singleton_eq_span_singleton.mpr ⟨v⁻¹, ?_⟩
      rfl
    have hIeq : I.1 = Ideal.span ({d} : Set D) := by
      have hproj_eq : ∀ J : Ideal D, (J.map (algebraMap D E)).comap (algebraMap D E) = J := by
        intro J
        refine le_antisymm (fun c hc => ?_) Ideal.le_comap_map
        have hmem : ∀ z ∈ J.map (algebraMap D E),
            ∃ p q : D, p ∈ J ∧ q ∈ J ∧ z = algebraMap D E p + algebraMap D E q * j := by
          intro z hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · rintro _ ⟨p, hp, rfl⟩
            exact ⟨p, 0, hp, J.zero_mem, by simp⟩
          · exact ⟨0, 0, J.zero_mem, J.zero_mem, by simp⟩
          · rintro _ _ _ _ ⟨p₁, q₁, hp₁, hq₁, rfl⟩ ⟨p₂, q₂, hp₂, hq₂, rfl⟩
            exact ⟨p₁ + p₂, q₁ + q₂, J.add_mem hp₁ hp₂, J.add_mem hq₁ hq₂, by
              simp only [map_add]
              ring⟩
          · rintro w _ _ ⟨p, q, hp, hq, rfl⟩
            rw [smul_eq_mul]
            rcases hspan w with ⟨u', v', rfl⟩
            refine ⟨u' * p - v' * q, u' * q + v' * p,
              J.sub_mem (J.mul_mem_left u' hp) (J.mul_mem_left v' hq),
              J.add_mem (J.mul_mem_left u' hq) (J.mul_mem_left v' hp), ?_⟩
            simp only [map_sub, map_add, map_mul]
            linear_combination (algebraMap D E v' * algebraMap D E q) * hj
        rcases hmem (algebraMap D E c) hc with ⟨p, q, hp, _, hpq⟩
        have h2cp : algebraMap D E (2 * c) = algebraMap D E (2 * p) := by
          have hsc := congr_arg σ hpq
          rw [hσD c, map_add, map_mul, hσD p, hσD q, hσj] at hsc
          simp only [map_mul, map_ofNat]
          linear_combination hpq + hsc
        exact (h2.mul_left_cancel (FaithfulSMul.algebraMap_injective D E h2cp)) ▸ hp
      calc
        I.1 = (I.1.map (algebraMap D E)).comap (algebraMap D E) := (hproj_eq I.1).symm
        _ = ((Ideal.span ({d} : Set D)).map (algebraMap D E)).comap (algebraMap D E) := by
          rw [hspan_d]
        _ = Ideal.span ({d} : Set D) := hproj_eq _
    ext
    change x.1 = 1
    rw [← hIx]
    exact (ClassGroup.mk0_eq_one_iff I.2).mpr ⟨⟨d, hIeq⟩⟩
  · intro q
    refine QuotientGroup.induction_on q fun u => ?_
    by_cases huneg : (u.1 : E) = -1
    · have hmem : u ∈ coboundarySubgrp σ hσ := by
        rcases neg_one_mem_coboundary σ hσ hj hσj with ⟨_, _, hcb⟩
        have hueq : u = ⟨-1, by ext; simp⟩ := Subtype.ext (Units.ext huneg)
        exact hueq ▸ hcb
      refine ⟨1, ?_⟩
      rw [map_one, eq_comm, QuotientGroup.eq_one_iff]
      exact hmem
    · have hu_norm : (u.1 : E) * σ (u.1 : E) = 1 := by
        have := congr_arg (fun w : Eˣ => (w : E)) u.2
        exact this
      let γ : E := 1 + σ (u.1 : E)
      have hσγ : σ γ = (u.1 : E) * γ := by
        change σ (1 + σ (u.1 : E)) = (u.1 : E) * (1 + σ (u.1 : E))
        rw [map_add, map_one, hσ2, mul_add, mul_one, hu_norm, add_comm]
      have hγ0 : γ ≠ 0 := by
        intro h0
        apply huneg
        have : σ γ = 0 := by rw [h0, map_zero]
        change σ (1 + σ (u.1 : E)) = 0 at this
        rw [map_add, map_one, hσ2] at this
        linear_combination this
      let J : Ideal E := Ideal.span {γ}
      have hJinv : ∀ z ∈ J, σ z ∈ J := by
        intro z hz
        rcases Ideal.mem_span_singleton.mp hz with ⟨c, rfl⟩
        rw [map_mul, hσγ]
        exact Ideal.mem_span_singleton.mpr ⟨(u.1 : E) * σ c, by ring⟩
      let I0 : Ideal D := J.comap (algebraMap D E)
      have hImap : I0.map (algebraMap D E) = J :=
        map_comap_eq_of_sigma_le h2 hj hspan σ hσD hσj hJinv
      have hI0_ne : I0 ≠ ⊥ := by
        intro hbot
        have hJbot : J = ⊥ := by rw [← hImap, hbot, Ideal.map_bot]
        exact hγ0 (Ideal.span_singleton_eq_bot.mp hJbot)
      let I : (Ideal D)⁰ := ⟨I0, mem_nonZeroDivisors_iff_ne_zero.mpr hI0_ne⟩
      have hker : ClassGroup.mk0 I ∈ MonoidHom.ker (ClassGroup.extendedHom D E) := by
        change ClassGroup.extendedHom D E (ClassGroup.mk0 I) = 1
        rw [ClassGroup.extendedHom_mk0]
        exact (ClassGroup.mk0_eq_one_iff (ClassGroup.extendedIdeal D E I).2).mpr
          ⟨⟨γ, hImap⟩⟩
      exact ⟨⟨ClassGroup.mk0 I, hker⟩,
        capitulationToCohomFun_spec σ hσ hσD ⟨ClassGroup.mk0 I, hker⟩ I rfl hγ0 hImap hσγ⟩

end QuadraticDescent

/-! ### Section 2: The elliptic curve `Y^2 = X^3 + X` and formal-group non-torsion -/

section EllipticFormalGroup

private def wCurve (R : Type*) [CommRing R] : WeierstrassCurve.Affine R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 1
  a₆ := 0

private lemma wCurve_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (wCurve R).map f = wCurve S := by
  ext <;> simp [wCurve]

private lemma wCurve_baseChange (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    (wCurve R).baseChange S = wCurve S :=
  wCurve_map (algebraMap R S)

private lemma wCurve_equation_iff {F : Type*} [Field F] (x y : F) :
    (wCurve F).Equation x y ↔ y ^ 2 = x ^ 3 + x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [wCurve]

private lemma wCurve_nonsingular_of_eq {F : Type*} [Field F] [CharZero F] {x y : F}
    (heq : y ^ 2 = x ^ 3 + x) : (wCurve F).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', wCurve_equation_iff]
  refine ⟨heq, ?_⟩
  simp only [wCurve, zero_mul, add_zero, mul_zero]
  by_cases hy : y = 0
  · left
    intro hx
    have hx' : 3 * x ^ 2 + 1 = 0 := by linear_combination -hx
    have hx3 : x ^ 3 + x = 0 := by rw [← heq, hy, zero_pow two_ne_zero]
    have h2x : (2 : F) * x = 0 := by linear_combination 3 * hx3 - x * hx'
    have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left two_ne_zero
    simp only [hx0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add] at hx'
    exact one_ne_zero hx'
  · right
    intro h
    have h2y : (2 : F) * y = 0 := by linear_combination h
    exact hy ((mul_eq_zero.mp h2y).resolve_left two_ne_zero)

private lemma wCurve_negY {F : Type*} [Field F] (x y : F) :
    (wCurve F).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, wCurve]

private lemma wCurve_addX {F : Type*} [Field F] (x₁ x₂ m : F) :
    (wCurve F).addX x₁ x₂ m = m ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, wCurve]

private lemma wCurve_addY {F : Type*} [Field F] (x₁ x₂ y₁ m : F) :
    (wCurve F).addY x₁ x₂ y₁ m = -(m * ((wCurve F).addX x₁ x₂ m - x₁) + y₁) := by
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, wCurve]

private lemma wCurve_slope_of_X_ne {F : Type*} [Field F] [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (hx : x₁ ≠ x₂) : (wCurve F).slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
  simp [WeierstrassCurve.Affine.slope, hx]

private lemma wCurve_slope_self {F : Type*} [Field F] [DecidableEq F] {x y : F}
    (hy : y ≠ -y) : (wCurve F).slope x x y y = (3 * x ^ 2 + 1) / (2 * y) := by
  have hy' : y ≠ (wCurve F).negY x y := by rwa [wCurve_negY]
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
  simp [wCurve]
  ring_nf

private noncomputable def sqrtOneAddX4Coeff (F : Type*) [Field F] : ℕ → F
  | 0 => 1
  | n + 1 =>
      ((if n + 1 = 4 then (1 : F) else 0) -
        (Finset.Ioo 0 (n + 1)).attach.sum fun i =>
          have _ : i.1 < n + 1 := (Finset.mem_Ioo.mp i.2).2
          have _ : n + 1 - i.1 < n + 1 := Nat.sub_lt (Nat.succ_pos n) (Finset.mem_Ioo.mp i.2).1
          sqrtOneAddX4Coeff F i.1 * sqrtOneAddX4Coeff F (n + 1 - i.1)) / 2

private noncomputable def sqrtOneAddX4 (F : Type*) [Field F] : PowerSeries F :=
  PowerSeries.mk (sqrtOneAddX4Coeff F)

private lemma sqrtOneAddX4_constantCoeff (F : Type*) [Field F] :
    PowerSeries.constantCoeff (sqrtOneAddX4 F) = 1 := by
  simp [sqrtOneAddX4, sqrtOneAddX4Coeff]

private lemma sqrtOneAddX4_sq (F : Type*) [Field F] [CharZero F] :
    sqrtOneAddX4 F ^ 2 = 1 + PowerSeries.X ^ 4 := by
  ext d
  rw [sq, PowerSeries.coeff_mul, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  cases d with
  | zero =>
    simp [sqrtOneAddX4, sqrtOneAddX4Coeff]
  | succ n =>
    have hsplit :
        (∑ p ∈ Finset.antidiagonal (n + 1),
          sqrtOneAddX4Coeff F p.1 * sqrtOneAddX4Coeff F p.2) =
        2 * sqrtOneAddX4Coeff F (n + 1) +
          ∑ i ∈ Finset.Ioo 0 (n + 1),
            sqrtOneAddX4Coeff F i * sqrtOneAddX4Coeff F (n + 1 - i) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
      have hIoo : Finset.range (n + 1) = insert 0 (Finset.Ioo 0 (n + 1)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
        omega
      rw [hIoo, Finset.sum_insert (by simp), Nat.sub_zero, Nat.sub_self, sqrtOneAddX4Coeff]
      ring
    simp only [sqrtOneAddX4, PowerSeries.coeff_mk]
    rw [hsplit]
    have hdef : sqrtOneAddX4Coeff F (n + 1) =
        ((if n + 1 = 4 then (1 : F) else 0) -
          ∑ i ∈ Finset.Ioo 0 (n + 1),
            sqrtOneAddX4Coeff F i * sqrtOneAddX4Coeff F (n + 1 - i)) / 2 := by
      conv_lhs => rw [sqrtOneAddX4Coeff]
      rw [Finset.sum_attach (Finset.Ioo 0 (n + 1))
        (fun i => sqrtOneAddX4Coeff F i * sqrtOneAddX4Coeff F (n + 1 - i))]
    rw [hdef, mul_div_cancel₀ _ two_ne_zero, sub_add_cancel]
    simp

private abbrev pFrac (F : Type*) [Field F] : Type _ :=
  FractionRing (PowerSeries F)

private instance pFrac_charZero (F : Type*) [Field F] [CharZero F] : CharZero (pFrac F) := by
  have hinj : Function.Injective ((algebraMap (PowerSeries F) (pFrac F)).comp PowerSeries.C) :=
    (IsFractionRing.injective (PowerSeries F) (pFrac F)).comp PowerSeries.C_injective
  exact (RingHom.charZero_iff hinj).mp inferInstance

private noncomputable def zElem (F : Type*) [Field F] : pFrac F :=
  algebraMap (PowerSeries F) (pFrac F) PowerSeries.X

private lemma zElem_ne_zero (F : Type*) [Field F] : zElem F ≠ 0 := by
  intro h
  have hX : (PowerSeries.X : PowerSeries F) = 0 :=
    IsFractionRing.injective (PowerSeries F) (pFrac F) (by rw [map_zero]; exact h)
  have h1 := congr_arg (PowerSeries.coeff 1) hX
  simp at h1

private def HasFormalPole {F : Type*} [Field F] (c : F)
    (P : (wCurve (pFrac F)).Point) : Prop :=
  c ≠ 0 ∧ ∃ (x y : pFrac F) (h : (wCurve (pFrac F)).Nonsingular x y)
    (fx fy : PowerSeries F),
    P = WeierstrassCurve.Affine.Point.some _ _ h ∧
    x = (zElem F)⁻¹ ^ 2 * algebraMap (PowerSeries F) (pFrac F) fx ∧
    y = (zElem F)⁻¹ ^ 3 * algebraMap (PowerSeries F) (pFrac F) fy ∧
    PowerSeries.constantCoeff fx = c⁻¹ ^ 2 ∧
    PowerSeries.constantCoeff fy = c⁻¹ ^ 3

private noncomputable def formalGenPoint (F : Type*) [Field F] [CharZero F] :
    (wCurve (pFrac F)).Point :=
  let x : pFrac F := (zElem F)⁻¹ ^ 2
  let y : pFrac F := (zElem F)⁻¹ ^ 3 * algebraMap (PowerSeries F) (pFrac F) (sqrtOneAddX4 F)
  have heq : y ^ 2 = x ^ 3 + x := by
    have hz : zElem F ≠ 0 := zElem_ne_zero F
    have hg : (algebraMap (PowerSeries F) (pFrac F) (sqrtOneAddX4 F)) ^ 2 = 1 + zElem F ^ 4 := by
      rw [← map_pow, sqrtOneAddX4_sq, map_add, map_one, map_pow]
      rfl
    dsimp only [x, y]
    rw [mul_pow, hg]
    field_simp [hz]
  WeierstrassCurve.Affine.Point.some _ _ (wCurve_nonsingular_of_eq heq)

private lemma hasFormalPole_gen (F : Type*) [Field F] [CharZero F] :
    HasFormalPole (1 : F) (formalGenPoint F) := by
  refine ⟨one_ne_zero, _, _, _, 1, sqrtOneAddX4 F, rfl, ?_, rfl, by simp, ?_⟩
  · simp
  · simp [sqrtOneAddX4_constantCoeff]

private lemma ps_inv_exists {F : Type*} [Field F] {f : PowerSeries F}
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    ∃ g : PowerSeries F, f * g = 1 ∧
      PowerSeries.constantCoeff g = (PowerSeries.constantCoeff f)⁻¹ := by
  rcases PowerSeries.isUnit_iff_constantCoeff.mpr hf.isUnit with ⟨u, rfl⟩
  refine ⟨↑u⁻¹, Units.mul_inv u, ?_⟩
  have h : PowerSeries.constantCoeff (u : PowerSeries F) *
      PowerSeries.constantCoeff (↑u⁻¹ : PowerSeries F) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  exact eq_inv_of_mul_eq_one_right h

private lemma hasFormalPole_double {F : Type*} [Field F] [CharZero F] [DecidableEq (pFrac F)]
    {c : F} {P : (wCurve (pFrac F)).Point} (hP : HasFormalPole c P) :
    HasFormalPole (2 * c) (P + P) := by
  rcases hP with ⟨hc, x, y, hns, fx, fy, rfl, hx, hy, hfx, hfy⟩
  have hz : zElem F ≠ 0 := zElem_ne_zero F
  have h2c : (2 : F) * c ≠ 0 := mul_ne_zero two_ne_zero hc
  have h2fy_cc : PowerSeries.constantCoeff (2 * fy) = 2 * c⁻¹ ^ 3 := by
    rw [map_mul, map_ofNat, hfy]
  have h2fy_ne : PowerSeries.constantCoeff (2 * fy) ≠ 0 := by
    rw [h2fy_cc]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (inv_ne_zero hc))
  rcases ps_inv_exists h2fy_ne with ⟨igy, higy, higy_cc⟩
  have h2y_ne : (2 : pFrac F) * y ≠ 0 := by
    intro h0
    have hfy0 : algebraMap (PowerSeries F) (pFrac F) (2 * fy) = 0 := by
      have : (zElem F)⁻¹ ^ 3 * algebraMap (PowerSeries F) (pFrac F) (2 * fy) = 0 := by
        rw [map_mul, map_ofNat, ← mul_left_comm, ← hy]
        exact h0
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 (inv_ne_zero hz))
    have : (2 : PowerSeries F) * fy = 0 :=
      IsFractionRing.injective (PowerSeries F) (pFrac F) (by rw [map_zero]; exact hfy0)
    exact h2fy_ne (by simp [this])
  have hy_ne_neg : y ≠ -y := fun h => h2y_ne (by linear_combination h)
  have hy_ne_negY : y ≠ (wCurve (pFrac F)).negY x y := by rwa [wCurve_negY]
  let fm : PowerSeries F := (3 * fx ^ 2 + PowerSeries.X ^ 4) * igy
  have hslope : (wCurve (pFrac F)).slope x x y y =
      (zElem F)⁻¹ * algebraMap (PowerSeries F) (pFrac F) fm := by
    rw [wCurve_slope_self hy_ne_neg, div_eq_iff h2y_ne]
    have hkey : (2 : pFrac F) * algebraMap (PowerSeries F) (pFrac F) fy *
        algebraMap (PowerSeries F) (pFrac F) igy = 1 := by
      have higyE := congr_arg (algebraMap (PowerSeries F) (pFrac F)) higy
      rw [map_mul, map_mul, map_ofNat, map_one] at higyE
      exact higyE
    have hfmE : algebraMap (PowerSeries F) (pFrac F) fm =
        (3 * (algebraMap (PowerSeries F) (pFrac F) fx) ^ 2 + zElem F ^ 4) *
          algebraMap (PowerSeries F) (pFrac F) igy := by
      simp only [fm, zElem, map_mul, map_add, map_ofNat, map_pow]
    rw [hx, hy, hfmE]
    have hz4 : (zElem F)⁻¹ ^ 4 * zElem F ^ 4 = 1 := by field_simp [hz]
    symm
    calc
      (zElem F)⁻¹ * ((3 * (algebraMap (PowerSeries F) (pFrac F) fx) ^ 2 + zElem F ^ 4) *
          algebraMap (PowerSeries F) (pFrac F) igy) *
          (2 * ((zElem F)⁻¹ ^ 3 * algebraMap (PowerSeries F) (pFrac F) fy))
          = (zElem F)⁻¹ ^ 4 * (3 * (algebraMap (PowerSeries F) (pFrac F) fx) ^ 2 + zElem F ^ 4) *
              (2 * algebraMap (PowerSeries F) (pFrac F) fy *
                algebraMap (PowerSeries F) (pFrac F) igy) := by ring
      _ = 3 * ((zElem F)⁻¹ ^ 2 * algebraMap (PowerSeries F) (pFrac F) fx) ^ 2 +
            (zElem F)⁻¹ ^ 4 * zElem F ^ 4 := by rw [hkey, mul_one]; ring
      _ = 3 * ((zElem F)⁻¹ ^ 2 * algebraMap (PowerSeries F) (pFrac F) fx) ^ 2 + 1 := by
          rw [hz4]
  have hfm_cc : PowerSeries.constantCoeff fm = 3 / (2 * c) := by
    simp only [fm, map_mul, map_add, map_ofNat, map_pow, hfx, PowerSeries.constantCoeff_X,
      higy_cc, h2fy_cc]
    field_simp [hc]
    ring
  let fx3 : PowerSeries F := fm ^ 2 - 2 * fx
  let fy3 : PowerSeries F := -(fm * (fx3 - fx) + fy)
  have haddX : (wCurve (pFrac F)).addX x x ((wCurve (pFrac F)).slope x x y y) =
      (zElem F)⁻¹ ^ 2 * algebraMap (PowerSeries F) (pFrac F) fx3 := by
    rw [wCurve_addX, hslope, hx]
    simp only [fx3, map_sub, map_pow, map_mul, map_ofNat]
    ring
  have haddY : (wCurve (pFrac F)).addY x x y ((wCurve (pFrac F)).slope x x y y) =
      (zElem F)⁻¹ ^ 3 * algebraMap (PowerSeries F) (pFrac F) fy3 := by
    rw [wCurve_addY, haddX, hslope, hx, hy]
    simp only [fy3, map_neg, map_add, map_mul, map_sub]
    ring
  refine ⟨h2c, _, _, _, fx3, fy3, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_negY,
    haddX, haddY, ?_, ?_⟩
  · simp only [fx3, map_sub, map_pow, map_mul, map_ofNat, hfm_cc, hfx]
    field_simp [hc]
    ring
  · simp only [fy3, fx3, map_neg, map_add, map_mul, map_sub, map_pow, map_ofNat, hfm_cc, hfx, hfy]
    field_simp [hc]
    ring

private lemma hasFormalPole_add_of_ne {F : Type*} [Field F] [CharZero F] [DecidableEq (pFrac F)]
    {c₁ c₂ : F} {P₁ P₂ : (wCurve (pFrac F)).Point} (hP₁ : HasFormalPole c₁ P₁)
    (hP₂ : HasFormalPole c₂ P₂) (hne : c₁ ≠ c₂) (hsum : c₁ + c₂ ≠ 0) :
    HasFormalPole (c₁ + c₂) (P₁ + P₂) := by
  rcases hP₁ with ⟨hc₁, x₁, y₁, hns₁, fx₁, fy₁, rfl, hx₁, hy₁, hfx₁, hfy₁⟩
  rcases hP₂ with ⟨hc₂, x₂, y₂, hns₂, fx₂, fy₂, rfl, hx₂, hy₂, hfx₂, hfy₂⟩
  have hz : zElem F ≠ 0 := zElem_ne_zero F
  have hdfx_cc : PowerSeries.constantCoeff (fx₁ - fx₂) = c₁⁻¹ ^ 2 - c₂⁻¹ ^ 2 := by
    rw [map_sub, hfx₁, hfx₂]
  have hdfx_ne : PowerSeries.constantCoeff (fx₁ - fx₂) ≠ 0 := by
    rw [hdfx_cc]
    have hfac : c₁⁻¹ ^ 2 - c₂⁻¹ ^ 2 = (c₂ - c₁) * (c₁ + c₂) / (c₁ ^ 2 * c₂ ^ 2) := by
      field_simp [hc₁, hc₂]
      ring
    rw [hfac]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne.symm) hsum)
      (mul_ne_zero (pow_ne_zero 2 hc₁) (pow_ne_zero 2 hc₂))
  rcases ps_inv_exists hdfx_ne with ⟨igx, higx, higx_cc⟩
  have hx_sub_ne : x₁ - x₂ ≠ 0 := by
    intro h0
    have : (zElem F)⁻¹ ^ 2 * algebraMap (PowerSeries F) (pFrac F) (fx₁ - fx₂) = 0 := by
      rw [map_sub, mul_sub, ← hx₁, ← hx₂]
      exact h0
    have hfx0 : fx₁ - fx₂ = 0 :=
      IsFractionRing.injective (PowerSeries F) (pFrac F)
        (by simpa using (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 (inv_ne_zero hz)))
    exact hdfx_ne (by simp [hfx0])
  have hx_ne : x₁ ≠ x₂ := sub_ne_zero.mp hx_sub_ne
  let fm : PowerSeries F := (fy₁ - fy₂) * igx
  have hslope : (wCurve (pFrac F)).slope x₁ x₂ y₁ y₂ =
      (zElem F)⁻¹ * algebraMap (PowerSeries F) (pFrac F) fm := by
    rw [wCurve_slope_of_X_ne hx_ne, div_eq_iff hx_sub_ne]
    have higxE : (algebraMap (PowerSeries F) (pFrac F) fx₁ -
        algebraMap (PowerSeries F) (pFrac F) fx₂) *
        algebraMap (PowerSeries F) (pFrac F) igx = 1 := by
      rw [← map_sub, ← map_mul, higx, map_one]
    rw [hx₁, hx₂, hy₁, hy₂]
    have hfmE : algebraMap (PowerSeries F) (pFrac F) fm =
        (algebraMap (PowerSeries F) (pFrac F) fy₁ - algebraMap (PowerSeries F) (pFrac F) fy₂) *
          algebraMap (PowerSeries F) (pFrac F) igx := by
      simp only [fm, map_mul, map_sub]
    rw [hfmE]
    symm
    calc
      (zElem F)⁻¹ * ((algebraMap (PowerSeries F) (pFrac F) fy₁ -
          algebraMap (PowerSeries F) (pFrac F) fy₂) *
          algebraMap (PowerSeries F) (pFrac F) igx) *
          ((zElem F)⁻¹ ^ 2 * algebraMap (PowerSeries F) (pFrac F) fx₁ -
            (zElem F)⁻¹ ^ 2 * algebraMap (PowerSeries F) (pFrac F) fx₂)
          = (zElem F)⁻¹ ^ 3 * (algebraMap (PowerSeries F) (pFrac F) fy₁ -
              algebraMap (PowerSeries F) (pFrac F) fy₂) *
              ((algebraMap (PowerSeries F) (pFrac F) fx₁ -
                algebraMap (PowerSeries F) (pFrac F) fx₂) *
                algebraMap (PowerSeries F) (pFrac F) igx) := by ring
      _ = (zElem F)⁻¹ ^ 3 * algebraMap (PowerSeries F) (pFrac F) fy₁ -
            (zElem F)⁻¹ ^ 3 * algebraMap (PowerSeries F) (pFrac F) fy₂ := by
          rw [higxE, mul_one, mul_sub]
  have hfm_cc : PowerSeries.constantCoeff fm =
      (c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2) / (c₁ * c₂ * (c₁ + c₂)) := by
    have hne' : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    simp only [fm, map_mul, map_sub, hfy₁, hfy₂, higx_cc, hdfx_cc]
    have hnum : c₁⁻¹ ^ 3 - c₂⁻¹ ^ 3 =
        (c₂ - c₁) * (c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2) / (c₁ ^ 3 * c₂ ^ 3) := by
      field_simp [hc₁, hc₂]
      ring
    have hden : c₁⁻¹ ^ 2 - c₂⁻¹ ^ 2 = (c₂ - c₁) * (c₁ + c₂) / (c₁ ^ 2 * c₂ ^ 2) := by
      field_simp [hc₁, hc₂]
      ring
    rw [hnum, hden]
    field_simp [hc₁, hc₂, hne', hsum]
  let fx3 : PowerSeries F := fm ^ 2 - fx₁ - fx₂
  let fy3 : PowerSeries F := -(fm * (fx3 - fx₁) + fy₁)
  have haddX : (wCurve (pFrac F)).addX x₁ x₂ ((wCurve (pFrac F)).slope x₁ x₂ y₁ y₂) =
      (zElem F)⁻¹ ^ 2 * algebraMap (PowerSeries F) (pFrac F) fx3 := by
    rw [wCurve_addX, hslope, hx₁, hx₂]
    simp only [fx3, map_sub, map_pow]
    ring
  have haddY : (wCurve (pFrac F)).addY x₁ x₂ y₁ ((wCurve (pFrac F)).slope x₁ x₂ y₁ y₂) =
      (zElem F)⁻¹ ^ 3 * algebraMap (PowerSeries F) (pFrac F) fy3 := by
    rw [wCurve_addY, haddX, hslope, hx₁, hy₁]
    simp only [fy3, map_neg, map_add, map_mul, map_sub]
    ring
  refine ⟨hsum, _, _, _, fx3, fy3, WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne,
    haddX, haddY, ?_, ?_⟩
  · simp only [fx3, map_sub, map_pow, hfm_cc, hfx₁, hfx₂]
    field_simp [hc₁, hc₂, hsum]
    ring
  · simp only [fy3, fx3, map_neg, map_add, map_mul, map_sub, map_pow, hfm_cc, hfx₁, hfx₂, hfy₁]
    field_simp [hc₁, hc₂, hsum]
    ring

private lemma hasFormalPole_nsmul (F : Type*) [Field F] [CharZero F] [DecidableEq (pFrac F)] :
    ∀ m : ℕ, 1 ≤ m → HasFormalPole (m : F) (m • formalGenPoint F)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simpa using hasFormalPole_gen F
  | 2, _ => by
      rw [two_nsmul]
      simpa using hasFormalPole_double (hasFormalPole_gen F)
  | n + 3, _ => by
      have ih := hasFormalPole_nsmul F (n + 2) (by omega)
      rw [succ_nsmul]
      have hne : ((n + 2 : ℕ) : F) ≠ (1 : F) := by exact_mod_cast (show n + 2 ≠ 1 by omega)
      have hsum : ((n + 2 : ℕ) : F) + (1 : F) ≠ 0 := by
        exact_mod_cast (show n + 2 + 1 ≠ 0 by omega)
      have hres := hasFormalPole_add_of_ne ih (hasFormalPole_gen F) hne hsum
      have hcast : ((n + 2 : ℕ) : F) + 1 = ((n + 3 : ℕ) : F) := by push_cast; ring
      rwa [hcast] at hres

private noncomputable def mapWPoint {F K₁ K₂ : Type*} [Field F] [Field K₁] [Field K₂]
    [DecidableEq K₁] [DecidableEq K₂] [Algebra F K₁] [Algebra F K₂] (ψ : K₁ →ₐ[F] K₂) :
    (wCurve K₁).Point →+ (wCurve K₂).Point where
  toFun P :=
    match P with
    | 0 => 0
    | WeierstrassCurve.Affine.Point.some x y h =>
        WeierstrassCurve.Affine.Point.some (ψ x) (ψ y) (by
          rw [WeierstrassCurve.Affine.nonsingular_iff', wCurve_equation_iff] at h ⊢
          refine ⟨by simpa [map_pow, map_add] using congr_arg ψ h.1, ?_⟩
          simp only [wCurve, zero_mul, add_zero, mul_zero] at h ⊢
          rcases h.2 with h1 | h2
          · left
            refine fun hc => h1 (ψ.injective ?_)
            rw [map_sub, map_zero, map_add, map_mul, map_ofNat, map_pow, map_one]
            exact hc
          · right
            refine fun hc => h2 (ψ.injective ?_)
            rw [map_mul, map_ofNat, map_zero]
            exact hc)
  map_zero' := rfl
  map_add' P₁ P₂ := by
    have h1 := wCurve_baseChange F K₁
    have h2 := wCurve_baseChange F K₂
    let f := WeierstrassCurve.Affine.Point.map (W' := wCurve F) (S := F) ψ
    rcases P₁ with _ | ⟨x₁, y₁, hp₁⟩ <;> rcases P₂ with _ | ⟨x₂, y₂, hp₂⟩
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (wCurve K₁).negY x₂ y₂
      · have hxy2 : ψ x₁ = ψ x₂ ∧ ψ y₁ = (wCurve K₂).negY (ψ x₂) (ψ y₂) := by
          refine ⟨congr_arg ψ hxy.1, ?_⟩
          rw [wCurve_negY] at hxy ⊢
          rw [hxy.2, map_neg]
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
          WeierstrassCurve.Affine.Point.add_of_Y_eq hxy2.1 hxy2.2]
      · have hxy2 : ¬ (ψ x₁ = ψ x₂ ∧ ψ y₁ = (wCurve K₂).negY (ψ x₂) (ψ y₂)) := by
          rintro ⟨ha, hb⟩
          apply hxy
          refine ⟨ψ.injective ha, ψ.injective ?_⟩
          rw [wCurve_negY, map_neg, ← wCurve_negY]
          exact hb
        have _ := h1
        have _ := h2
        have _ := f
        rw [WeierstrassCurve.Affine.Point.add_some hxy,
          WeierstrassCurve.Affine.Point.add_some hxy2]
        have hslope : ψ ((wCurve K₁).slope x₁ x₂ y₁ y₂) =
            (wCurve K₂).slope (ψ x₁) (ψ x₂) (ψ y₁) (ψ y₂) := by
          by_cases hx : x₁ = x₂
          · have hy1 : y₁ ≠ -y₂ := fun hy => hxy ⟨hx, by rwa [wCurve_negY]⟩
            have hy1' : y₁ ≠ (wCurve K₁).negY x₂ y₂ := by rwa [wCurve_negY]
            have hy2' : ψ y₁ ≠ (wCurve K₂).negY (ψ x₂) (ψ y₂) := by
              rw [wCurve_negY]
              exact fun h => hy1 (ψ.injective (by rwa [map_neg]))
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy1',
              WeierstrassCurve.Affine.slope_of_Y_ne (congr_arg ψ hx) hy2']
            simp [wCurve, sub_neg_eq_add, map_ofNat]
          · have hx2 : ψ x₁ ≠ ψ x₂ := fun h => hx (ψ.injective h)
            rw [wCurve_slope_of_X_ne hx, wCurve_slope_of_X_ne hx2, map_div₀, map_sub, map_sub]
        have haddX : ψ ((wCurve K₁).addX x₁ x₂ ((wCurve K₁).slope x₁ x₂ y₁ y₂)) =
            (wCurve K₂).addX (ψ x₁) (ψ x₂) ((wCurve K₂).slope (ψ x₁) (ψ x₂) (ψ y₁) (ψ y₂)) := by
          rw [wCurve_addX, wCurve_addX, map_sub, map_sub, map_pow, hslope]
        have haddY : ψ ((wCurve K₁).addY x₁ x₂ y₁ ((wCurve K₁).slope x₁ x₂ y₁ y₂)) =
            (wCurve K₂).addY (ψ x₁) (ψ x₂) (ψ y₁)
              ((wCurve K₂).slope (ψ x₁) (ψ x₂) (ψ y₁) (ψ y₂)) := by
          rw [wCurve_addY, wCurve_addY, map_neg, map_add, map_mul, map_sub, haddX, hslope]
        exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨haddX, haddY⟩

private lemma mapWPoint_injective {F K₁ K₂ : Type*} [Field F] [Field K₁] [Field K₂]
    [DecidableEq K₁] [DecidableEq K₂] [Algebra F K₁] [Algebra F K₂] (ψ : K₁ →ₐ[F] K₂) :
    Function.Injective (mapWPoint ψ) := by
  rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h
  · rfl
  · exact absurd h.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · exact absurd h (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · rcases (WeierstrassCurve.Affine.Point.some.injEq ..).mp h with ⟨hx, hy⟩
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨ψ.injective hx, ψ.injective hy⟩

private lemma mapWPoint_comp {F K₁ K₂ K₃ : Type*} [Field F] [Field K₁] [Field K₂] [Field K₃]
    [DecidableEq K₁] [DecidableEq K₂] [DecidableEq K₃]
    [Algebra F K₁] [Algebra F K₂] [Algebra F K₃]
    (ψ₂ : K₂ →ₐ[F] K₃) (ψ₁ : K₁ →ₐ[F] K₂) (P : (wCurve K₁).Point) :
    mapWPoint ψ₂ (mapWPoint ψ₁ P) = mapWPoint (ψ₂.comp ψ₁) P := by
  cases P <;> rfl

private lemma formal_nsmul_not_mem_const (F : Type*) [Field F] [CharZero F]
    [DecidableEq F] [DecidableEq (pFrac F)] {m : ℕ} (hm : 1 ≤ m) (R : (wCurve F).Point) :
    m • formalGenPoint F ≠ mapWPoint (Algebra.ofId F (pFrac F)) R := by
  rcases hasFormalPole_nsmul F m hm with ⟨hc, x, y, hns, fx, _, hP, hx, _, hfx, _⟩
  intro heq
  rw [hP] at heq
  cases R with
  | zero =>
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns heq
  | some rx ry hr =>
    have hx_eq : x = algebraMap F (pFrac F) rx :=
      ((WeierstrassCurve.Affine.Point.some.injEq ..).mp heq).1
    have hps_eq : algebraMap (PowerSeries F) (pFrac F) fx =
        algebraMap (PowerSeries F) (pFrac F) (PowerSeries.X ^ 2 * PowerSeries.C rx) := by
      have hz : zElem F ≠ 0 := zElem_ne_zero F
      rw [map_mul, map_pow]
      change algebraMap (PowerSeries F) (pFrac F) fx =
        zElem F ^ 2 * algebraMap (PowerSeries F) (pFrac F) (PowerSeries.C rx)
      have halg : algebraMap F (pFrac F) rx =
          algebraMap (PowerSeries F) (pFrac F) (PowerSeries.C rx) := rfl
      rw [← halg, ← hx_eq, hx]
      field_simp [hz]
    have hfx_eq : fx = PowerSeries.X ^ 2 * PowerSeries.C rx :=
      IsFractionRing.injective (PowerSeries F) (pFrac F) hps_eq
    have hcc0 : PowerSeries.constantCoeff fx = 0 := by
      rw [hfx_eq, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow two_ne_zero, zero_mul]
    rw [hfx] at hcc0
    exact pow_ne_zero 2 (inv_ne_zero hc) hcc0

private lemma zElem_inv_sq_transcendental (F : Type*) [Field F] {p : F[X]}
    (hp : Polynomial.aeval ((zElem F)⁻¹ ^ 2) p = 0) : p = 0 := by
  by_contra hne
  let d := p.natDegree
  let q : PowerSeries F :=
    ∑ i ∈ Finset.range (d + 1), PowerSeries.C (p.coeff i) * PowerSeries.X ^ (2 * (d - i))
  have hqE : algebraMap (PowerSeries F) (pFrac F) q = 0 := by
    have hz : zElem F ≠ 0 := zElem_ne_zero F
    have hmul : zElem F ^ (2 * d) * Polynomial.aeval ((zElem F)⁻¹ ^ 2) p =
        algebraMap (PowerSeries F) (pFrac F) q := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Algebra.smul_def, map_mul, map_pow]
      have halg : algebraMap (PowerSeries F) (pFrac F) (PowerSeries.C (p.coeff i)) =
          algebraMap F (pFrac F) (p.coeff i) := rfl
      have hzpow : algebraMap (PowerSeries F) (pFrac F) PowerSeries.X = zElem F := rfl
      rw [halg, hzpow]
      have hexp : 2 * d = 2 * (d - i) + 2 * i := by omega
      rw [hexp, pow_add, ← pow_mul, inv_pow]
      have hzi : zElem F ^ (2 * i) ≠ 0 := pow_ne_zero _ hz
      calc
        zElem F ^ (2 * (d - i)) * zElem F ^ (2 * i) *
            (algebraMap F (pFrac F) (p.coeff i) * (zElem F ^ (2 * i))⁻¹)
            = algebraMap F (pFrac F) (p.coeff i) * zElem F ^ (2 * (d - i)) *
              (zElem F ^ (2 * i) * (zElem F ^ (2 * i))⁻¹) := by ring
        _ = algebraMap F (pFrac F) (p.coeff i) * zElem F ^ (2 * (d - i)) := by
              rw [mul_inv_cancel₀ hzi, mul_one]
    rw [← hmul, hp, mul_zero]
  have hq0 : q = 0 :=
    IsFractionRing.injective (PowerSeries F) (pFrac F) (by rw [map_zero]; exact hqE)
  have hcc : PowerSeries.constantCoeff q = p.leadingCoeff := by
    simp only [q, map_sum, map_mul, PowerSeries.constantCoeff_C, map_pow,
      PowerSeries.constantCoeff_X]
    rw [Finset.sum_eq_single d]
    · rw [Nat.sub_self, mul_zero, pow_zero, mul_one]
      rfl
    · intro i hi hid
      have hilt : i < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hid
      have hne0 : 2 * (d - i) ≠ 0 := by omega
      rw [zero_pow hne0, mul_zero]
    · intro hd
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
  rw [hq0, map_zero] at hcc
  exact Polynomial.leadingCoeff_ne_zero.mpr hne hcc.symm

private noncomputable def coordEvalAlgHom {F L : Type*} [Field F] [Field L] [Algebra F L]
    (a b : L) (hab : b ^ 2 = a ^ 3 + a) : (wCurve F).CoordinateRing →ₐ[F] L := by
  let fx : F[X] →ₐ[F] L := Polynomial.aeval a
  have hpoly : (wCurve F).polynomial =
      Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.X) := by
    simp [WeierstrassCurve.Affine.polynomial, wCurve]
  have hvan : Polynomial.eval₂ fx.toRingHom b (wCurve F).polynomial = 0 := by
    rw [hpoly]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change b ^ 2 - fx (Polynomial.X ^ 3 + Polynomial.X) = 0
    simp only [fx, map_add, map_pow, Polynomial.aeval_X]
    exact sub_eq_zero.mpr hab
  let rHom : (wCurve F).CoordinateRing →+* L := AdjoinRoot.lift fx.toRingHom b hvan
  exact
    { rHom with
      commutes' := fun c => by
        change rHom (AdjoinRoot.of (wCurve F).polynomial (Polynomial.C c)) = algebraMap F L c
        simp [rHom, fx] }

private lemma coordEvalAlgHom_of {F L : Type*} [Field F] [Field L] [Algebra F L]
    {a b : L} (hab : b ^ 2 = a ^ 3 + a) (p : F[X]) :
    coordEvalAlgHom (F := F) a b hab (algebraMap F[X] (wCurve F).CoordinateRing p) =
      Polynomial.aeval a p := by
  simp [coordEvalAlgHom]

private lemma coordEvalAlgHom_root {F L : Type*} [Field F] [Field L] [Algebra F L]
    {a b : L} (hab : b ^ 2 = a ^ 3 + a) :
    coordEvalAlgHom (F := F) a b hab (AdjoinRoot.root (wCurve F).polynomial) = b := by
  simp [coordEvalAlgHom]

private lemma coordEvalAlgHom_injective {F L : Type*} [Field F] [Field L] [Algebra F L]
    {a b : L} (hab : b ^ 2 = a ^ 3 + a)
    (htr : ∀ p : F[X], Polynomial.aeval a p = 0 → p = 0) :
    Function.Injective (coordEvalAlgHom (F := F) a b hab) := by
  refine (RingHom.injective_iff_ker_eq_bot (coordEvalAlgHom (F := F) a b hab).toRingHom).mpr
    (eq_bot_iff.mpr fun z hz => ?_)
  let B := WeierstrassCurve.Affine.CoordinateRing.basis (wCurve F)
  let p : F[X] := B.repr z 0
  let q : F[X] := B.repr z 1
  have hz_eq : z = algebraMap F[X] (wCurve F).CoordinateRing p +
      algebraMap F[X] (wCurve F).CoordinateRing q *
        AdjoinRoot.root (wCurve F).polynomial := by
    have h := (B.sum_repr z).symm
    rw [Fin.sum_univ_two] at h
    simpa [B, p, q, WeierstrassCurve.Affine.CoordinateRing.basis_apply, Algebra.smul_def] using h
  have hev : Polynomial.aeval a p + Polynomial.aeval a q * b = 0 := by
    have h0 : coordEvalAlgHom (F := F) a b hab z = 0 := hz
    rw [hz_eq, map_add, map_mul] at h0
    rw [coordEvalAlgHom_of hab p, coordEvalAlgHom_of hab q, coordEvalAlgHom_root hab] at h0
    exact h0
  have hpq_ev : Polynomial.aeval a (p ^ 2 - q ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)) = 0 := by
    simp only [map_sub, map_pow, map_mul, map_add, Polynomial.aeval_X]
    have hpb : Polynomial.aeval a p = -(Polynomial.aeval a q * b) := eq_neg_of_add_eq_zero_left hev
    rw [hpb, neg_sq, mul_pow, hab]
    ring
  have hpq : p ^ 2 = q ^ 2 * (Polynomial.X ^ 3 + Polynomial.X) :=
    sub_eq_zero.mp (htr _ hpq_ev)
  have hq0 : q = 0 := by
    by_contra hqne
    have hdeg_cubic : (Polynomial.X ^ 3 + Polynomial.X : F[X]).natDegree = 3 := by
      compute_degree!
    have hcubic : (Polynomial.X ^ 3 + Polynomial.X : F[X]) ≠ 0 := by
      intro hc
      simp [hc] at hdeg_cubic
    have hpne : p ≠ 0 := by
      intro hp0
      rw [hp0, zero_pow two_ne_zero] at hpq
      exact mul_ne_zero (pow_ne_zero 2 hqne) hcubic hpq.symm
    have hd := congr_arg Polynomial.natDegree hpq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero 2 hqne) hcubic,
      Polynomial.natDegree_pow, hdeg_cubic] at hd
    omega
  have hp0 : p = 0 := by simpa [hq0] using hpq
  rw [hz_eq, hp0, hq0, map_zero, zero_mul, add_zero]
  rfl

private lemma transcendental_point_nsmul_not_in_subfield {F : Subfield ℂ}
    [DecidableEq F] [DecidableEq ℂ] {a b : ℂ}
    (hab : b ^ 2 = a ^ 3 + a) (htr : ∀ p : F[X], Polynomial.aeval a p = 0 → p = 0)
    {m : ℕ} (hm : 1 ≤ m) (R : (wCurve F).Point) :
    m • (WeierstrassCurve.Affine.Point.some _ _ (wCurve_nonsingular_of_eq hab) :
      (wCurve ℂ).Point) ≠ mapWPoint (Algebra.ofId F ℂ) R := by
  let CR := (wCurve F).CoordinateRing
  let FF := (wCurve F).FunctionField
  let _ : DecidableEq FF := Classical.decEq FF
  let _ : DecidableEq (pFrac F) := Classical.decEq (pFrac F)
  let gC : CR →ₐ[F] ℂ := coordEvalAlgHom a b hab
  have hgC_inj : Function.Injective gC := coordEvalAlgHom_injective hab htr
  let φC : FF →ₐ[F] ℂ := IsFractionRing.liftAlgHom hgC_inj
  have _ : CharZero FF := (RingHom.charZero_iff φC.injective).mpr inferInstance
  let ax : pFrac F := (zElem F)⁻¹ ^ 2
  let ay : pFrac F := (zElem F)⁻¹ ^ 3 * algebraMap (PowerSeries F) (pFrac F) (sqrtOneAddX4 F)
  have haxy : ay ^ 2 = ax ^ 3 + ax := by
    have hz : zElem F ≠ 0 := zElem_ne_zero F
    have hg : (algebraMap (PowerSeries F) (pFrac F) (sqrtOneAddX4 F)) ^ 2 = 1 + zElem F ^ 4 := by
      rw [← map_pow, sqrtOneAddX4_sq, map_add, map_one, map_pow]
      rfl
    dsimp only [ax, ay]
    rw [mul_pow, hg]
    field_simp [hz]
  let gL : CR →ₐ[F] pFrac F := coordEvalAlgHom ax ay haxy
  have hgL_inj : Function.Injective gL :=
    coordEvalAlgHom_injective haxy (fun _ hp => zElem_inv_sq_transcendental F hp)
  let φL : FF →ₐ[F] pFrac F := IsFractionRing.liftAlgHom hgL_inj
  let gx : FF := algebraMap CR FF (AdjoinRoot.of (wCurve F).polynomial Polynomial.X)
  let gy : FF := algebraMap CR FF (AdjoinRoot.root (wCurve F).polynomial)
  have hxC : φC gx = a :=
    (IsFractionRing.lift_algebraMap hgC_inj _).trans
      ((coordEvalAlgHom_of hab Polynomial.X).trans (Polynomial.aeval_X a))
  have hyC : φC gy = b :=
    (IsFractionRing.lift_algebraMap hgC_inj _).trans (coordEvalAlgHom_root hab)
  have hxL : φL gx = ax :=
    (IsFractionRing.lift_algebraMap hgL_inj _).trans
      ((coordEvalAlgHom_of haxy Polynomial.X).trans (Polynomial.aeval_X ax))
  have hyL : φL gy = ay :=
    (IsFractionRing.lift_algebraMap hgL_inj _).trans (coordEvalAlgHom_root haxy)
  have hgxy : gy ^ 2 = gx ^ 3 + gx := by
    apply φC.injective
    change φC (gy ^ 2) = φC (gx ^ 3 + gx)
    rw [map_pow, map_add, map_pow, hxC, hyC, hab]
  let Q0 : (wCurve FF).Point :=
    WeierstrassCurve.Affine.Point.some _ _ (wCurve_nonsingular_of_eq hgxy)
  have hQC : mapWPoint φC Q0 =
      WeierstrassCurve.Affine.Point.some _ _ (wCurve_nonsingular_of_eq hab) :=
    (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hxC, hyC⟩
  have hQL : mapWPoint φL Q0 = formalGenPoint F :=
    (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hxL, hyL⟩
  let inclFF : F →ₐ[F] FF := Algebra.ofId F FF
  have hcompC : φC.comp inclFF = Algebra.ofId F ℂ := AlgHom.ext fun c => φC.commutes c
  have hcompL : φL.comp inclFF = Algebra.ofId F (pFrac F) := AlgHom.ext fun c => φL.commutes c
  intro heq
  have hC : mapWPoint φC (m • Q0) = mapWPoint φC (mapWPoint inclFF R) := by
    rw [map_nsmul, hQC, mapWPoint_comp, hcompC]
    exact heq
  have hFF : m • Q0 = mapWPoint inclFF R := mapWPoint_injective φC hC
  have hL : m • formalGenPoint F = mapWPoint (Algebra.ofId F (pFrac F)) R := by
    rw [← hQL, ← map_nsmul, hFF, mapWPoint_comp, hcompL]
  exact formal_nsmul_not_mem_const F hm R hL

end EllipticFormalGroup


/-! ### Section 3: Transcendental parameters and `ℤ`-independent points with `Q̄_n = Q_n + T` -/

section TranscendentalPoints

private lemma countable_subfield_closure {s : Set ℂ} (hs : s.Countable) :
    (Subfield.closure s : Set ℂ).Countable := by
  let R : Subring ℂ := Subring.closure s
  have hR : (R : Set ℂ).Countable := by
    let S1 : Set ℂ := insert (-1 : ℂ) s
    have hS1 : S1.Countable := hs.insert (-1)
    have _ : Countable S1 := hS1.to_subtype
    let Mset : Set ℂ :=
      ⋃ n : ℕ, Set.range (fun f : Fin n → S1 => (List.ofFn fun i => (f i : ℂ)).prod)
    have hMcnt : Mset.Countable := Set.countable_iUnion fun _ => Set.countable_range _
    have _ : Countable Mset := hMcnt.to_subtype
    have hMmul : ∀ {x₁ x₂ : ℂ}, x₁ ∈ Mset → x₂ ∈ Mset → x₁ * x₂ ∈ Mset := by
      intro x₁ x₂ h₁ h₂
      rcases Set.mem_iUnion.mp h₁ with ⟨n₁, f₁, rfl⟩
      rcases Set.mem_iUnion.mp h₂ with ⟨n₂, f₂, rfl⟩
      refine Set.mem_iUnion.mpr ⟨n₁ + n₂, Fin.addCases f₁ f₂, ?_⟩
      dsimp only
      rw [← List.prod_append]
      congr 1
      refine List.ext_getElem (by simp) fun k hk₁ _ => ?_
      rw [List.getElem_ofFn]
      by_cases hk : k < n₁
      · have hk' : k < (List.ofFn fun i : Fin n₁ => (f₁ i : ℂ)).length := by simpa using hk
        rw [List.getElem_append_left hk', List.getElem_ofFn]
        have hcast : (⟨k, by simpa using hk₁⟩ : Fin (n₁ + n₂)) =
          Fin.castAdd n₂ ⟨k, hk⟩ := Fin.ext rfl
        rw [hcast, Fin.addCases_left]
      · have hk' : (List.ofFn fun i : Fin n₁ => (f₁ i : ℂ)).length ≤ k := by
          simpa using Nat.le_of_not_lt hk
        rw [List.getElem_append_right hk', List.getElem_ofFn]
        have hge : n₁ ≤ k := Nat.le_of_not_lt hk
        have hlt₂ : k - n₁ < n₂ := by simp only [List.length_ofFn] at hk₁; omega
        have hcast : (⟨k, by simpa using hk₁⟩ : Fin (n₁ + n₂)) =
          Fin.natAdd n₁ ⟨k - n₁, hlt₂⟩ := Fin.ext (Nat.add_sub_of_le hge).symm
        rw [hcast, Fin.addCases_right]
        simp
    have hm1 : (-1 : ℂ) ∈ Mset :=
      Set.mem_iUnion.mpr ⟨1, fun _ => ⟨-1, Set.mem_insert _ _⟩, by simp⟩
    let Aset : Set ℂ :=
      ⋃ n : ℕ, Set.range (fun f : Fin n → Mset => (List.ofFn fun i => (f i : ℂ)).sum)
    have hAcnt : Aset.Countable := Set.countable_iUnion fun _ => Set.countable_range _
    have hAadd : ∀ {x₁ x₂ : ℂ}, x₁ ∈ Aset → x₂ ∈ Aset → x₁ + x₂ ∈ Aset := by
      intro x₁ x₂ h₁ h₂
      rcases Set.mem_iUnion.mp h₁ with ⟨n₁, f₁, rfl⟩
      rcases Set.mem_iUnion.mp h₂ with ⟨n₂, f₂, rfl⟩
      refine Set.mem_iUnion.mpr ⟨n₁ + n₂, Fin.addCases f₁ f₂, ?_⟩
      dsimp only
      rw [← List.sum_append]
      congr 1
      refine List.ext_getElem (by simp) fun k hk₁ _ => ?_
      rw [List.getElem_ofFn]
      by_cases hk : k < n₁
      · have hk' : k < (List.ofFn fun i : Fin n₁ => (f₁ i : ℂ)).length := by simpa using hk
        rw [List.getElem_append_left hk', List.getElem_ofFn]
        have hcast : (⟨k, by simpa using hk₁⟩ : Fin (n₁ + n₂)) =
          Fin.castAdd n₂ ⟨k, hk⟩ := Fin.ext rfl
        rw [hcast, Fin.addCases_left]
      · have hk' : (List.ofFn fun i : Fin n₁ => (f₁ i : ℂ)).length ≤ k := by
          simpa using Nat.le_of_not_lt hk
        rw [List.getElem_append_right hk', List.getElem_ofFn]
        have hge : n₁ ≤ k := Nat.le_of_not_lt hk
        have hlt₂ : k - n₁ < n₂ := by simp only [List.length_ofFn] at hk₁; omega
        have hcast : (⟨k, by simpa using hk₁⟩ : Fin (n₁ + n₂)) =
          Fin.natAdd n₁ ⟨k - n₁, hlt₂⟩ := Fin.ext (Nat.add_sub_of_le hge).symm
        rw [hcast, Fin.addCases_right]
        simp
    have hsub : (R : Set ℂ) ⊆ Aset := by
      intro z hz
      let Asub : Subring ℂ :=
        { carrier := Aset
          zero_mem' := Set.mem_iUnion.mpr ⟨0, Fin.elim0, by simp⟩
          one_mem' := Set.mem_iUnion.mpr
            ⟨1, fun _ => ⟨1, Set.mem_iUnion.mpr ⟨0, Fin.elim0, by simp⟩⟩, by simp⟩
          add_mem' := hAadd
          neg_mem' := fun {y} hy => by
            rcases Set.mem_iUnion.mp hy with ⟨n, f, rfl⟩
            refine Set.mem_iUnion.mpr ⟨n, fun i => ⟨-1 * (f i : ℂ), hMmul hm1 (f i).2⟩, ?_⟩
            dsimp only
            have : (List.ofFn fun i : Fin n => (-1 : ℂ) * (f i : ℂ)) =
                (List.ofFn fun i : Fin n => (f i : ℂ)).map ((-1 : ℂ) * ·) :=
              List.ext_getElem (by simp) fun _ _ _ => by simp
            rw [this, List.sum_map_mul_left, neg_one_mul, List.map_id']
          mul_mem' := fun {x₁ x₂} h₁ h₂ => by
            rcases Set.mem_iUnion.mp h₁ with ⟨n₁, f₁, rfl⟩
            have hml : ∀ (m : ℕ) (g : Fin m → Mset),
                (List.ofFn fun i : Fin m => (g i : ℂ)).sum * x₂ ∈ Aset := by
              intro m
              induction m with
              | zero =>
                intro _
                simp only [List.ofFn_zero, List.sum_nil, zero_mul]
                exact Set.mem_iUnion.mpr ⟨0, Fin.elim0, by simp⟩
              | succ m ih =>
                intro g
                rw [List.ofFn_succ, List.sum_cons, add_mul]
                refine hAadd ?_ (by simpa using ih fun i => g i.succ)
                rcases Set.mem_iUnion.mp h₂ with ⟨n₂, f₂, rfl⟩
                refine Set.mem_iUnion.mpr ⟨n₂, fun j => ⟨(g 0 : ℂ) * (f₂ j : ℂ),
                  hMmul (g 0).2 (f₂ j).2⟩, ?_⟩
                dsimp only
                have : (List.ofFn fun j : Fin n₂ => (g 0 : ℂ) * (f₂ j : ℂ)) =
                    (List.ofFn fun j : Fin n₂ => (f₂ j : ℂ)).map ((g 0 : ℂ) * ·) :=
                  List.ext_getElem (by simp) fun _ _ _ => by simp
                rw [this, List.sum_map_mul_left, List.map_id']
            exact hml n₁ f₁ }
      have hleA : R ≤ Asub := Subring.closure_le.mpr fun y hy => Set.mem_iUnion.mpr
        ⟨1, fun _ => ⟨y, Set.mem_iUnion.mpr
          ⟨1, fun _ => ⟨y, Set.mem_insert_of_mem _ hy⟩, by simp⟩⟩, by simp⟩
      exact hleA hz
    exact hAcnt.mono hsub
  let Q : Subfield ℂ :=
    { carrier := {z : ℂ | ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ z = a * b⁻¹}
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
        exact ⟨a₁ * a₂, R.mul_mem ha₁ ha₂, b₁ * b₂, R.mul_mem hb₁ hb₂,
          mul_ne_zero hb₁0 hb₂0, by rw [mul_inv]; ring⟩
      one_mem' := ⟨1, R.one_mem, 1, R.one_mem, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁,
          R.add_mem (R.mul_mem ha₁ hb₂) (R.mul_mem ha₂ hb₁),
          b₁ * b₂, R.mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
        field_simp [hb₁0, hb₂0]
      zero_mem' := ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        exact ⟨-a, R.neg_mem ha, b, hb, hb0, by ring⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [mul_inv, inv_inv, mul_comm]⟩ }
  have hle : Subfield.closure s ≤ Q := Subfield.closure_le.mpr fun x hx =>
    ⟨x, Subring.subset_closure hx, 1, R.one_mem, one_ne_zero, by simp⟩
  have _ : Countable R := hR.to_subtype
  have hQ : (Q : Set ℂ).Countable := by
    have hsub : (Q : Set ℂ) ⊆ Set.range (fun p : R × R => (p.1 : ℂ) * (p.2 : ℂ)⁻¹) := by
      rintro z ⟨a, ha, b, hb, _, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    exact (Set.countable_range _).mono hsub
  exact hQ.mono hle

private lemma countable_polynomial_of_countable {F : Type*} [Field F] (hF : Countable F) :
    Countable F[X] := by
  let _ := hF
  have hcov : (Set.univ : Set F[X]) ⊆ ⋃ n : ℕ,
      Set.range (fun f : Fin n → F => ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ i.1) := by
    intro p _
    refine Set.mem_iUnion.mpr ⟨p.natDegree + 1, fun i => p.coeff i.1, ?_⟩
    dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C (p.coeff k) * Polynomial.X ^ k)]
    exact (Polynomial.as_sum_range_C_mul_X_pow p).symm
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion fun _ => Set.countable_range _).mono hcov)

private lemma exists_transcendental_in_Ioo (F : Subfield ℂ) (hF : (F : Set ℂ).Countable) :
    ∃ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ p : F[X], Polynomial.aeval (t : ℂ) p = 0 → p = 0 := by
  let _ : DecidableEq ℂ := Classical.decEq ℂ
  have hFc : Countable F := hF.to_subtype
  have _ : Countable F[X] := countable_polynomial_of_countable hFc
  let algSet : Set ℝ :=
    ⋃ p : {q : F[X] // q ≠ 0}, {t : ℝ | Polynomial.aeval (t : ℂ) p.1 = 0}
  have halg_cnt : algSet.Countable := by
    refine Set.countable_iUnion fun p => ?_
    let qC : ℂ[X] := Polynomial.map (algebraMap F ℂ) p.1
    have hqC : qC ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap F ℂ).injective).mpr p.2
    have hfinC : {z : ℂ | qC.eval z = 0}.Finite := by
      refine qC.roots.toFinset.finite_toSet.subset fun z hz => ?_
      simpa [hqC] using hz
    have hsub : {t : ℝ | Polynomial.aeval (t : ℂ) p.1 = 0} ⊆
        (fun t : ℝ => (t : ℂ)) ⁻¹' {z : ℂ | qC.eval z = 0} := by
      intro t ht
      change (Polynomial.map (algebraMap F ℂ) p.1).eval (t : ℂ) = 0
      rwa [Polynomial.eval_map]
    exact (hfinC.preimage Complex.ofReal_injective.injOn).countable.mono hsub
  have hIoo_uncnt : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    intro hcnt
    let emb : ℝ → ℝ := fun x => (1 + x / (1 + |x|)) / 2
    have hmem : ∀ x : ℝ, emb x ∈ Set.Ioo (0 : ℝ) 1 := by
      intro x
      have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
      have h1 : -(1 + |x|) < x := by linarith [neg_abs_le x]
      have h2 : x < 1 + |x| := by linarith [le_abs_self x]
      have hd1 : (-1 : ℝ) < x / (1 + |x|) := by rwa [lt_div_iff₀ hpos, neg_one_mul]
      have hd2 : x / (1 + |x|) < 1 := by rwa [div_lt_iff₀ hpos, one_mul]
      exact ⟨by dsimp [emb]; linarith, by dsimp [emb]; linarith⟩
    have hinj : Function.Injective emb := by
      intro x y hxy
      have hxpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
      have hypos : 0 < 1 + |y| := by linarith [abs_nonneg y]
      have hdiv : x / (1 + |x|) = y / (1 + |y|) := by dsimp [emb] at hxy; linarith
      have hsign : 0 ≤ x ↔ 0 ≤ y := by
        constructor <;> intro h
        · have h0 : 0 ≤ y / (1 + |y|) := hdiv ▸ div_nonneg h hxpos.le
          have hm := mul_le_mul_of_nonneg_right h0 hypos.le
          rwa [zero_mul, div_mul_cancel₀ _ hypos.ne'] at hm
        · have h0 : 0 ≤ x / (1 + |x|) := hdiv.symm ▸ div_nonneg h hypos.le
          have hm := mul_le_mul_of_nonneg_right h0 hxpos.le
          rwa [zero_mul, div_mul_cancel₀ _ hxpos.ne'] at hm
      have hmul : x * (1 + |y|) = y * (1 + |x|) :=
        (div_eq_div_iff hxpos.ne' hypos.ne').mp hdiv
      by_cases hx0 : 0 ≤ x
      · have hy0 : 0 ≤ y := hsign.mp hx0
        rw [abs_of_nonneg hx0, abs_of_nonneg hy0] at hmul
        linarith
      · have hy0 : y < 0 := lt_of_not_ge (fun hy => hx0 (hsign.mpr hy))
        rw [abs_of_neg (lt_of_not_ge hx0), abs_of_neg hy0] at hmul
        linarith
    apply Cardinal.not_countable_real
    exact (hcnt.preimage hinj).mono fun x _ => hmem x
  have hne : (Set.Ioo (0 : ℝ) 1 \ algSet).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hIoo_uncnt (halg_cnt.mono hemp)
  rcases hne with ⟨t, ht, hnot⟩
  refine ⟨t, ht, fun p hp => ?_⟩
  by_contra hp0
  exact hnot (Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hp⟩)

private noncomputable def baseSubfieldAux : (n : ℕ) →
    {t : Fin n → ℝ // ∀ k, t k ∈ Set.Ioo (0 : ℝ) 1}
  | 0 => ⟨Fin.elim0, fun k => Fin.elim0 k⟩
  | n + 1 =>
      let prev := baseSubfieldAux n
      let genSet : Set ℂ :=
        insert Complex.I
          ((Set.range fun k : Fin n => ((prev.1 k : ℝ) : ℂ)) ∪
            (Set.range fun k : Fin n => ((Real.sqrt (4 - prev.1 k ^ 4) : ℝ) : ℂ)))
      have hcnt : (Subfield.closure genSet : Set ℂ).Countable :=
        countable_subfield_closure
          (((Set.countable_range _).union (Set.countable_range _)).insert Complex.I)
      let tn := Classical.choose (exists_transcendental_in_Ioo (Subfield.closure genSet) hcnt)
      have htn := (Classical.choose_spec
        (exists_transcendental_in_Ioo (Subfield.closure genSet) hcnt)).1
      ⟨Fin.snoc prev.1 tn, fun k => by
        refine Fin.lastCases ?_ ?_ k
        · rw [Fin.snoc_last]; exact htn
        · intro i; rw [Fin.snoc_castSucc]; exact prev.2 i⟩

private noncomputable def prevField (n : ℕ) : Subfield ℂ :=
  let prev := baseSubfieldAux n
  Subfield.closure
    (insert Complex.I
      ((Set.range fun k : Fin n => ((prev.1 k : ℝ) : ℂ)) ∪
        (Set.range fun k : Fin n => ((Real.sqrt (4 - prev.1 k ^ 4) : ℝ) : ℂ))))

private noncomputable def tSeq (n : ℕ) : ℝ :=
  (baseSubfieldAux (n + 1)).1 (Fin.last n)

private lemma baseSubfieldAux_prefix : ∀ {m n : ℕ} (h : m < n),
    (baseSubfieldAux n).1 ⟨m, h⟩ = tSeq m
  | m, n + 1, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · have hcast : (⟨m, h⟩ : Fin (n + 1)) = Fin.castSucc ⟨m, hlt⟩ := Fin.ext rfl
        have hsnoc : (baseSubfieldAux (n + 1)).1 ⟨m, h⟩ =
            (baseSubfieldAux n).1 ⟨m, hlt⟩ := by
          rw [hcast]
          change Fin.snoc (α := fun _ => ℝ) (baseSubfieldAux n).1 _ (Fin.castSucc ⟨m, hlt⟩) = _
          exact Fin.snoc_castSucc _ _ _
        exact hsnoc.trans (baseSubfieldAux_prefix hlt)
      · rfl

private lemma tSeq_mem_Ioo (n : ℕ) : tSeq n ∈ Set.Ioo (0 : ℝ) 1 :=
  (baseSubfieldAux (n + 1)).2 (Fin.last n)

private lemma tSeq_pos (n : ℕ) : 0 < tSeq n := (tSeq_mem_Ioo n).1

private lemma tSeq_lt_one (n : ℕ) : tSeq n < 1 := (tSeq_mem_Ioo n).2

private lemma tSeq_transcendental (n : ℕ) {p : (prevField n)[X]}
    (hp : Polynomial.aeval ((tSeq n : ℝ) : ℂ) p = 0) : p = 0 := by
  have hcnt : (prevField n : Set ℂ).Countable :=
    countable_subfield_closure
      (((Set.countable_range _).union (Set.countable_range _)).insert Complex.I)
  have hspec := (Classical.choose_spec (exists_transcendental_in_Ioo (prevField n) hcnt)).2
  have ht : tSeq n = Classical.choose (exists_transcendental_in_Ioo (prevField n) hcnt) := by
    dsimp [tSeq, baseSubfieldAux, prevField]
    exact Fin.snoc_last _ _
  rw [ht] at hp
  exact hspec p hp

private noncomputable def sSeq (n : ℕ) : ℝ :=
  Real.sqrt (4 - tSeq n ^ 4)

private lemma tSeq_pow4_lt_one (n : ℕ) : tSeq n ^ 4 < 1 := by
  have h0 : 0 ≤ tSeq n := (tSeq_pos n).le
  have h1 : tSeq n < 1 := tSeq_lt_one n
  have h2 : tSeq n ^ 2 < 1 := by nlinarith
  have h20 : 0 ≤ tSeq n ^ 2 := sq_nonneg (tSeq n)
  nlinarith

private lemma sSeq_pos (n : ℕ) : 0 < sSeq n :=
  Real.sqrt_pos.mpr (by linarith [tSeq_pow4_lt_one n])

private lemma sSeq_sq (n : ℕ) : sSeq n ^ 2 = 4 - tSeq n ^ 4 :=
  Real.sq_sqrt (by linarith [tSeq_pow4_lt_one n])

private lemma tSeq_mem_prevField {k n : ℕ} (hk : k < n) :
    ((tSeq k : ℝ) : ℂ) ∈ prevField n := by
  apply Subfield.subset_closure
  refine Set.mem_insert_of_mem _ (Or.inl ⟨⟨k, hk⟩, ?_⟩)
  simp [baseSubfieldAux_prefix hk]

private lemma sSeq_mem_prevField {k n : ℕ} (hk : k < n) :
    ((sSeq k : ℝ) : ℂ) ∈ prevField n := by
  apply Subfield.subset_closure
  refine Set.mem_insert_of_mem _ (Or.inr ⟨⟨k, hk⟩, ?_⟩)
  simp [sSeq, baseSubfieldAux_prefix hk]

private lemma I_mem_prevField (n : ℕ) : Complex.I ∈ prevField n :=
  Subfield.subset_closure (Set.mem_insert _ _)

private lemma tSeq_injective : Function.Injective tSeq := by
  have hlt : ∀ {m n : ℕ}, m < n → tSeq m ≠ tSeq n := by
    intro m n hmn heq
    let c : prevField n := ⟨((tSeq m : ℝ) : ℂ), tSeq_mem_prevField hmn⟩
    let p : (prevField n)[X] := Polynomial.X - Polynomial.C c
    have hp0 : Polynomial.aeval ((tSeq n : ℝ) : ℂ) p = 0 := by
      simp only [p, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      change ((tSeq n : ℝ) : ℂ) - ((tSeq m : ℝ) : ℂ) = 0
      rw [heq, sub_self]
    have hp := tSeq_transcendental n hp0
    have h1 := congr_arg (fun q : (prevField n)[X] => q.coeff 1) hp
    simp [p] at h1
  intro m n heq
  rcases lt_trichotomy m n with h | rfl | h
  · exact absurd heq (hlt h)
  · rfl
  · exact absurd heq.symm (hlt h)

private noncomputable def aSeq (n : ℕ) : ℂ :=
  (-((tSeq n : ℝ) : ℂ) ^ 2 + Complex.I * ((sSeq n : ℝ) : ℂ)) / 2

private noncomputable def bSeq (n : ℕ) : ℂ :=
  Complex.I * ((tSeq n : ℝ) : ℂ) * aSeq n

private abbrev conjC : ℂ →+* ℂ := starRingEnd ℂ

private lemma conj_aSeq (n : ℕ) :
    conjC (aSeq n) = (-((tSeq n : ℝ) : ℂ) ^ 2 - Complex.I * ((sSeq n : ℝ) : ℂ)) / 2 := by
  simp only [aSeq, map_div₀, map_add, map_neg, map_pow, Complex.conj_ofReal, map_mul,
    Complex.conj_I, map_ofNat]
  ring

private lemma aSeq_add_conj (n : ℕ) :
    aSeq n + conjC (aSeq n) = -((tSeq n : ℝ) : ℂ) ^ 2 := by
  rw [conj_aSeq, aSeq]
  ring

private lemma aSeq_mul_conj (n : ℕ) :
    aSeq n * conjC (aSeq n) = 1 := by
  have hs : ((sSeq n : ℝ) : ℂ) ^ 2 = 4 - ((tSeq n : ℝ) : ℂ) ^ 4 := by
    exact_mod_cast sSeq_sq n
  rw [conj_aSeq, aSeq]
  calc
    (-((tSeq n : ℝ) : ℂ) ^ 2 + Complex.I * ((sSeq n : ℝ) : ℂ)) / 2 *
        ((-((tSeq n : ℝ) : ℂ) ^ 2 - Complex.I * ((sSeq n : ℝ) : ℂ)) / 2)
        = (((tSeq n : ℝ) : ℂ) ^ 4 - Complex.I ^ 2 * ((sSeq n : ℝ) : ℂ) ^ 2) / 4 := by ring
    _ = 1 := by
        rw [Complex.I_sq, hs]
        ring

private lemma aSeq_ne_zero (n : ℕ) : aSeq n ≠ 0 :=
  left_ne_zero_of_mul_eq_one (aSeq_mul_conj n)

private lemma conj_aSeq_ne_zero (n : ℕ) : conjC (aSeq n) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (aSeq_mul_conj n)

private lemma aSeq_ne_conj (n : ℕ) : aSeq n ≠ conjC (aSeq n) := by
  intro h
  have hs0 : Complex.I * ((sSeq n : ℝ) : ℂ) = 0 := by
    rw [conj_aSeq, aSeq] at h
    linear_combination h
  have : ((sSeq n : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hs0).resolve_left Complex.I_ne_zero
  exact (sSeq_pos n).ne' (Complex.ofReal_eq_zero.mp this)

private lemma bSeq_ne_zero (n : ℕ) : bSeq n ≠ 0 :=
  mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (tSeq_pos n).ne')) (aSeq_ne_zero n)

private lemma conj_bSeq (n : ℕ) :
    conjC (bSeq n) = -(Complex.I * ((tSeq n : ℝ) : ℂ) * conjC (aSeq n)) := by
  simp only [bSeq, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma conj_bSeq_ne_zero (n : ℕ) : conjC (bSeq n) ≠ 0 := by
  intro h
  have : conjC (conjC (bSeq n)) = 0 := by rw [h, map_zero]
  rw [Complex.conj_conj] at this
  exact bSeq_ne_zero n this

private lemma aSeq_disjoint {m n : ℕ} (hmn : m ≠ n) :
    aSeq m ≠ aSeq n ∧ aSeq m ≠ conjC (aSeq n) ∧
      conjC (aSeq m) ≠ aSeq n ∧ conjC (aSeq m) ≠ conjC (aSeq n) := by
  have hre_a : ∀ k, (aSeq k).re = -tSeq k ^ 2 / 2 := fun k => by
    simp [aSeq, sq, div_eq_mul_inv]
  have hre_ca : ∀ k, (conjC (aSeq k)).re = -tSeq k ^ 2 / 2 := fun k => by
    simp [hre_a]
  have hre_ne : -tSeq m ^ 2 / 2 ≠ -tSeq n ^ 2 / 2 := by
    intro h
    have hsq : tSeq m ^ 2 = tSeq n ^ 2 := by linarith
    have heq : tSeq m = tSeq n := by
      nlinarith [tSeq_pos m, tSeq_pos n]
    exact hmn (tSeq_injective heq)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hre_ne
  · simpa [hre_a] using congr_arg Complex.re h
  · simpa [hre_a, hre_ca] using congr_arg Complex.re h
  · simpa [hre_a, hre_ca] using congr_arg Complex.re h
  · simpa [hre_ca] using congr_arg Complex.re h

private lemma bSeq_sq (n : ℕ) : bSeq n ^ 2 = aSeq n ^ 3 + aSeq n := by
  calc
    bSeq n ^ 2 = Complex.I ^ 2 * ((tSeq n : ℝ) : ℂ) ^ 2 * aSeq n ^ 2 := by
      dsimp [bSeq]
      ring
    _ = -((tSeq n : ℝ) : ℂ) ^ 2 * aSeq n ^ 2 := by rw [Complex.I_sq]; ring
    _ = (aSeq n + conjC (aSeq n)) * aSeq n ^ 2 := by rw [aSeq_add_conj]
    _ = aSeq n ^ 3 + aSeq n * conjC (aSeq n) * aSeq n := by ring
    _ = aSeq n ^ 3 + aSeq n := by rw [aSeq_mul_conj, one_mul]

private lemma conj_bSeq_sq (n : ℕ) :
    conjC (bSeq n) ^ 2 = conjC (aSeq n) ^ 3 + conjC (aSeq n) := by
  simpa [map_pow, map_add] using congr_arg conjC (bSeq_sq n)

private noncomputable def qPt (n : ℕ) : (wCurve ℂ).Point :=
  WeierstrassCurve.Affine.Point.some _ _ (wCurve_nonsingular_of_eq (bSeq_sq n))

private noncomputable def qBarPt (n : ℕ) : (wCurve ℂ).Point :=
  WeierstrassCurve.Affine.Point.some _ _ (wCurve_nonsingular_of_eq (conj_bSeq_sq n))

private noncomputable def tPt : (wCurve ℂ).Point :=
  WeierstrassCurve.Affine.Point.some _ _
    (wCurve_nonsingular_of_eq (x := (0 : ℂ)) (y := (0 : ℂ)) (by norm_num))

private lemma tPt_ne_zero : tPt ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma neg_tPt : -tPt = tPt := by
  rw [tPt, WeierstrassCurve.Affine.Point.neg_some]
  exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨rfl, by rw [wCurve_negY, neg_zero]⟩

private lemma tPt_add_self [DecidableEq ℂ] : tPt + tPt = 0 :=
  WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [wCurve_negY, neg_zero])

private lemma zsmul_tPt_eq_zero_iff [DecidableEq ℂ] (r : ℤ) : r • tPt = 0 ↔ Even r := by
  have hstep : ∀ k : ℤ, (2 * k) • tPt = 0 := by
    intro k
    rw [mul_comm, mul_zsmul, two_zsmul, tPt_add_self, zsmul_zero]
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨fun _ => ⟨k, rfl⟩, fun _ => ?_⟩
    simpa [two_mul] using hstep k
  · refine ⟨fun h => ?_, fun hev => absurd hev (Int.not_even_iff_odd.mpr ⟨k, rfl⟩)⟩
    rw [add_zsmul, hstep k, zero_add, one_zsmul] at h
    exact absurd h tPt_ne_zero

private lemma qBarPt_eq_qPt_add_tPt [DecidableEq ℂ] (n : ℕ) : qBarPt n = qPt n + tPt := by
  dsimp [qPt, qBarPt, tPt]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne (aSeq_ne_zero n)]
  have hm : (wCurve ℂ).slope (aSeq n) 0 (bSeq n) 0 = Complex.I * ((tSeq n : ℝ) : ℂ) := by
    rw [wCurve_slope_of_X_ne (aSeq_ne_zero n), sub_zero, sub_zero, bSeq,
      mul_div_cancel_right₀ _ (aSeq_ne_zero n)]
  have hx : (wCurve ℂ).addX (aSeq n) 0 ((wCurve ℂ).slope (aSeq n) 0 (bSeq n) 0) =
      conjC (aSeq n) := by
    rw [wCurve_addX, hm, sub_zero, mul_pow, Complex.I_sq]
    linear_combination -(aSeq_add_conj n)
  have hy : (wCurve ℂ).addY (aSeq n) 0 (bSeq n) ((wCurve ℂ).slope (aSeq n) 0 (bSeq n) 0) =
      conjC (bSeq n) := by
    rw [wCurve_addY, hx, hm, conj_bSeq, bSeq]
    ring
  exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx.symm, hy.symm⟩

private lemma aSeq_transcendental (n : ℕ) {p : (prevField n)[X]}
    (hp : Polynomial.aeval (aSeq n) p = 0) : p = 0 := by
  by_contra hp0
  let d : ℕ := p.natDegree
  have hsub_alg : ∀ q : (prevField n)[X], q ≠ 0 → Polynomial.aeval (aSeq n) q = 0 →
      ∃ r : (prevField n)[X], r ≠ 0 ∧ Polynomial.aeval ((tSeq n : ℝ) : ℂ) r = 0 := by
    intro q hq0
    -- Use the conjugate relation a^2 + t^2 a + 1 = 0 in (prevField n)[t][a]:
    -- Eliminate aSeq n between q(X) and X^2 + T^2 X + 1 over (prevField n)(T).
    let K := FractionRing (prevField n)[X]
    let T : K := algebraMap (prevField n)[X] K Polynomial.X
    let embF : prevField n →+* K :=
      (algebraMap (prevField n)[X] K).comp Polynomial.C
    let qK : K[X] := Polynomial.map embF q
    have hqK0 : qK ≠ 0 := (Polynomial.map_ne_zero_iff embF.injective).mpr hq0
    let mK : K[X] := Polynomial.X ^ 2 + Polynomial.C (T ^ 2) * Polynomial.X + 1
    have hmK_deg : mK.natDegree = 2 := by dsimp [mK]; compute_degree!
    have hmK_lc : mK.leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, hmK_deg]
      simp only [mK, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_true,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
      norm_num
    have hmK_monic : mK.Monic := hmK_lc
    have hmK_no_root : ∀ u : K, mK.eval u ≠ 0 := by
      intro u hu
      have hev : u ^ 2 + T ^ 2 * u + 1 = 0 := by simpa [mK] using hu
      have hcontra : False := by
        rcases IsLocalization.surj (prevField n)[X]⁰ u with ⟨⟨f, g⟩, hfg⟩
        have hg0 : (g : (prevField n)[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp g.2
        have hpoly : f ^ 2 + Polynomial.X ^ 2 * f * (g : (prevField n)[X]) +
            (g : (prevField n)[X]) ^ 2 = 0 := by
          apply IsFractionRing.injective (prevField n)[X] K
          simp only [map_add, map_pow, map_mul, map_zero]
          have h1 := congr_arg (· * (algebraMap (prevField n)[X] K g.1) ^ 2) hev
          have h2 : (u * algebraMap (prevField n)[X] K g.1) ^ 2 +
              T ^ 2 * (u * algebraMap (prevField n)[X] K g.1) *
                algebraMap (prevField n)[X] K g.1 +
              (algebraMap (prevField n)[X] K g.1) ^ 2 = 0 := by
            simp only [zero_mul] at h1
            linear_combination h1
          rw [hfg] at h2
          exact h2
        let gc : (prevField n)[X] := EuclideanDomain.gcd f g.1
        have hgc0 : gc ≠ 0 := fun h0 =>
          hg0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right f g.1))
        rcases EuclideanDomain.gcd_dvd_left f g.1 with ⟨f₁, hf₁⟩
        rcases EuclideanDomain.gcd_dvd_right f g.1 with ⟨g₁, hg₁⟩
        have hg₁0 : g₁ ≠ 0 := fun h0 => hg0 (by rw [hg₁, h0, mul_zero])
        have hpoly₁ : f₁ ^ 2 + Polynomial.X ^ 2 * f₁ * g₁ + g₁ ^ 2 = 0 :=
          mul_left_cancel₀ (pow_ne_zero 2 hgc0) (by
            have hp' : (gc * f₁) ^ 2 + Polynomial.X ^ 2 * (gc * f₁) * (gc * g₁) +
                (gc * g₁) ^ 2 = 0 := by rw [← hf₁, ← hg₁]; exact hpoly
            linear_combination hp')
        have hf₁0 : f₁ ≠ 0 := fun h0 => by simp [h0, hg₁0] at hpoly₁
        have hcop₁ : IsCoprime f₁ g₁ := by
          refine isCoprime_of_dvd f₁ g₁ (fun h => hf₁0 h.1)
            fun z hnu _ hzf hzg => hnu ?_
          have h1 : gc * z ∣ f := by rw [hf₁]; exact mul_dvd_mul_left gc hzf
          have h2 : gc * z ∣ g.1 := by rw [hg₁]; exact mul_dvd_mul_left gc hzg
          rcases EuclideanDomain.dvd_gcd h1 h2 with ⟨c, hc⟩
          exact IsUnit.of_mul_eq_one c (mul_left_cancel₀ hgc0 (by
            change gc * (z * c) = gc * 1; linear_combination -hc))
        have huf : IsUnit f₁ := (hcop₁.pow_right (n := 2)).isUnit_of_dvd' (dvd_refl f₁)
          ⟨-(Polynomial.X ^ 2 * g₁ + f₁), by linear_combination hpoly₁⟩
        have hug : IsUnit g₁ := (hcop₁.symm.pow_right (n := 2)).isUnit_of_dvd' (dvd_refl g₁)
          ⟨-(Polynomial.X ^ 2 * f₁ + g₁), by linear_combination hpoly₁⟩
        have hdf : f₁.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huf
        have hdg : g₁.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hug
        have hdm : (Polynomial.X ^ 2 * f₁ * g₁).natDegree = 2 := by
          rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) hf₁0) hg₁0,
            Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hf₁0,
            Polynomial.natDegree_X_pow, hdf, hdg]
        have hsum_eq : f₁ ^ 2 + g₁ ^ 2 = -(Polynomial.X ^ 2 * f₁ * g₁) :=
          eq_neg_of_add_eq_zero_left (by linear_combination hpoly₁)
        have hle : (f₁ ^ 2 + g₁ ^ 2).natDegree ≤ 0 := by
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          simp [Polynomial.natDegree_pow, hdf, hdg]
        rw [hsum_eq, Polynomial.natDegree_neg, hdm] at hle
        omega
      exact hcontra
    have hmK_irred : Irreducible mK := by
      refine ⟨Polynomial.not_isUnit_of_natDegree_pos mK (by omega), fun a b hab => ?_⟩
      have ha0 : a ≠ 0 := fun h => hmK_monic.ne_zero (by simp [hab, h])
      have hb0 : b ≠ 0 := fun h => hmK_monic.ne_zero (by simp [hab, h])
      have hdab : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hmK_deg]
      by_cases ha1 : a.natDegree = 1
      · exfalso
        have ha_lc : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
          ext i
          rcases i with _ | _ | i
          · simp
          · simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp
        have hroot : a.eval (-a.coeff 0 / a.coeff 1) = 0 := by
          let c0 := a.coeff 0
          let c1 := a.coeff 1
          have ha' : a = Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := ha_eq
          change a.eval (-c0 / c1) = 0
          rw [ha']
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          rw [mul_div_cancel₀ _ ha_lc, neg_add_cancel]
        exact hmK_no_root (-a.coeff 0 / a.coeff 1) (by simp [hab, hroot])
      · rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with h0 | h0
        · refine Or.inl (Polynomial.isUnit_iff.mpr ⟨a.coeff 0, isUnit_iff_ne_zero.mpr fun hc =>
            ha0 ?_, (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩)
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
        · refine Or.inr (Polynomial.isUnit_iff.mpr ⟨b.coeff 0, isUnit_iff_ne_zero.mpr fun hc =>
            hb0 ?_, (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩)
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have hnot_dvd : ¬ (mK ∣ qK) := by
      rintro ⟨s, hs⟩
      have hs0 : s ≠ 0 := fun h0 => hqK0 (by simp [hs, h0])
      -- Clear denominators in s: write s_i = num_i / D, so D * qK = mK * S in F[T][X].
      -- Compare T-degrees across the X-coefficients of D * qK = mK * S.
      -- The maximal T-degree among coefficients of mK * S equals 2 + M.
      -- whereas max deg_T of D*qK is deg_T(D), so max deg_T(S_j) + 2 <= deg_T(D);
      -- The top index realizing T-degree M yields T-degree M + 2 at X^{j0 + 1}.
      have hexD : ∃ D : (prevField n)[X], D ≠ 0 ∧ ∀ j ≤ s.natDegree,
          ∃ sj : (prevField n)[X],
            algebraMap (prevField n)[X] K D * s.coeff j =
              algebraMap (prevField n)[X] K sj := by
        suffices ∀ m : ℕ, ∃ D : (prevField n)[X], D ≠ 0 ∧ ∀ j < m,
            ∃ sj : (prevField n)[X],
              algebraMap (prevField n)[X] K D * s.coeff j =
                algebraMap (prevField n)[X] K sj from by
          rcases this (s.natDegree + 1) with ⟨D, hD, h⟩
          exact ⟨D, hD, fun j hj => h j (Nat.lt_succ_of_le hj)⟩
        intro m
        induction m with
        | zero => exact ⟨1, one_ne_zero, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ m ih =>
          rcases ih with ⟨D, hD, hDm⟩
          rcases IsLocalization.surj (prevField n)[X]⁰ (s.coeff m) with ⟨⟨fm, gm⟩, hfgm⟩
          have hgm : (gm : (prevField n)[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp gm.2
          refine ⟨D * gm, mul_ne_zero hD hgm, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · rcases hDm j hlt with ⟨sj, hsj⟩
            refine ⟨sj * gm, ?_⟩
            simp only [map_mul]
            linear_combination algebraMap (prevField n)[X] K (gm : (prevField n)[X]) * hsj
          · refine ⟨D * fm, ?_⟩
            simp only [map_mul]
            linear_combination algebraMap (prevField n)[X] K D * hfgm
      rcases hexD with ⟨D, hD0, hDs⟩
      let sc : ℕ → (prevField n)[X] := fun j =>
        if hj : j ≤ s.natDegree then Classical.choose (hDs j hj) else 0
      have hsc_spec : ∀ j : ℕ,
          algebraMap (prevField n)[X] K D * s.coeff j =
            algebraMap (prevField n)[X] K (sc j) := by
        intro j
        by_cases hj : j ≤ s.natDegree
        · simp only [sc, dif_pos hj]
          exact Classical.choose_spec (hDs j hj)
        · simp only [sc, dif_neg hj, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj),
            mul_zero, map_zero]
      have hcoeff_eq : ∀ j : ℕ,
          D * Polynomial.C (q.coeff j) =
            (if 2 ≤ j then sc (j - 2) else 0) +
              (if 1 ≤ j then Polynomial.X ^ 2 * sc (j - 1) else 0) + sc j := by
        intro j
        apply IsFractionRing.injective (prevField n)[X] K
        have hcj := congr_arg (fun r : K[X] => algebraMap (prevField n)[X] K D * r.coeff j) hs
        have hlhs : algebraMap (prevField n)[X] K D * qK.coeff j =
            algebraMap (prevField n)[X] K (D * Polynomial.C (q.coeff j)) := by
          simp [qK, embF, map_mul]
        have hrhs : algebraMap (prevField n)[X] K D * (mK * s).coeff j =
            algebraMap (prevField n)[X] K
              ((if 2 ≤ j then sc (j - 2) else 0) +
                (if 1 ≤ j then Polynomial.X ^ 2 * sc (j - 1) else 0) + sc j) := by
          have hmKs : (mK * s).coeff j =
              (if 2 ≤ j then s.coeff (j - 2) else 0) +
                (if 1 ≤ j then T ^ 2 * s.coeff (j - 1) else 0) + s.coeff j := by
            simp only [mK, add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
              Polynomial.coeff_X_pow_mul', Polynomial.coeff_C_mul]
            have h1 : (Polynomial.X * s).coeff j = if 1 ≤ j then s.coeff (j - 1) else 0 := by
              simpa using Polynomial.coeff_X_pow_mul' s 1 j
            rw [h1, mul_ite, mul_zero]
          rw [hmKs, mul_add, mul_add, map_add, map_add, hsc_spec j]
          congr 2
          · split_ifs with h2
            · exact hsc_spec (j - 2)
            · simp
          · split_ifs with h1
            · rw [← mul_left_comm, hsc_spec (j - 1), map_mul, map_pow]
            · simp
        rw [← hlhs, hcj, hrhs]
      have hsc_ne : ∃ j ∈ Finset.range (s.natDegree + 1), sc j ≠ 0 := by
        refine ⟨s.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
        intro h0
        have := hsc_spec s.natDegree
        rw [h0, map_zero] at this
        have hDne : algebraMap (prevField n)[X] K D ≠ 0 := fun h =>
          hD0 (IsFractionRing.injective (prevField n)[X] K (by simpa using h))
        exact Polynomial.leadingCoeff_ne_zero.mpr hs0 ((mul_eq_zero.mp this).resolve_left hDne)
      let Nz := (Finset.range (s.natDegree + 1)).filter fun j => sc j ≠ 0
      have hNz : Nz.Nonempty := by
        rcases hsc_ne with ⟨j, hj, hne⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hne⟩⟩
      let M : ℕ := Nz.sup' hNz fun j => (sc j).natDegree
      have hsc_le : ∀ j : ℕ, sc j ≠ 0 → (sc j).natDegree ≤ M := by
        intro j hne
        have hj : j ≤ s.natDegree := by
          by_contra hgt
          exact hne (by simp [sc, dif_neg hgt])
        exact Finset.le_sup' (f := fun i => (sc i).natDegree)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hne⟩)
      let Top := Nz.filter fun j => (sc j).natDegree = M
      have hTop : Top.Nonempty := by
        rcases Finset.exists_mem_eq_sup' hNz (fun j => (sc j).natDegree) with ⟨j, hj, hjM⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjM.symm⟩⟩
      let j0 : ℕ := Top.max' hTop
      have hj0_mem : j0 ∈ Top := Finset.max'_mem Top hTop
      have hj0_ne : sc j0 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj0_mem).1).2
      have hj0_deg : (sc j0).natDegree = M := (Finset.mem_filter.mp hj0_mem).2
      have hMD : M + 2 ≤ D.natDegree := by
        have heq1 := hcoeff_eq (j0 + 1)
        have hmid_ne : Polynomial.X ^ 2 * sc j0 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) hj0_ne
        have hmid_deg : (Polynomial.X ^ 2 * sc j0).natDegree = M + 2 := by
          rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hj0_ne,
            Polynomial.natDegree_X_pow, hj0_deg]
          omega
        have hother_lt :
            ((if 2 ≤ j0 + 1 then sc (j0 + 1 - 2) else 0) + sc (j0 + 1)).natDegree < M + 2 := by
          refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
          · split_ifs with h2
            · by_cases h0 : sc (j0 + 1 - 2) = 0
              · rw [h0, Polynomial.natDegree_zero]; omega
              · linarith [hsc_le _ h0]
            · rw [Polynomial.natDegree_zero]; omega
          · by_cases h0 : sc (j0 + 1) = 0
            · rw [h0, Polynomial.natDegree_zero]; omega
            · linarith [hsc_le _ h0]
        have hrhs_eq : (if 2 ≤ j0 + 1 then sc (j0 + 1 - 2) else 0) +
            (if 1 ≤ j0 + 1 then Polynomial.X ^ 2 * sc j0 else 0) + sc (j0 + 1) =
            Polynomial.X ^ 2 * sc j0 +
              ((if 2 ≤ j0 + 1 then sc (j0 + 1 - 2) else 0) + sc (j0 + 1)) := by
          have h1 : 1 ≤ j0 + 1 := by omega
          rw [if_pos h1]
          ring
        have hrhs_deg : (D * Polynomial.C (q.coeff (j0 + 1))).natDegree = M + 2 := by
          rw [heq1]
          simp only [Nat.add_sub_cancel]
          rw [hrhs_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rwa [hmid_deg])]
          exact hmid_deg
        have hqne : q.coeff (j0 + 1) ≠ 0 := by
          intro h0
          simp [h0] at hrhs_deg
        rw [Polynomial.natDegree_mul_C hqne] at hrhs_deg
        omega
      -- Conversely, inspect j = j0 + 1: q.coeff (j0 + 1) ≠ 0, so D.natDegree = M + 2.
      -- Wait: inspect the MINIMUM k with D ∣ sc k? Even simpler: substitute X = 0 no,
      -- inspect coeff (j0 + 1): D * C c = X^2 * sc j0 + sc(j0-1) + sc(j0+1), and check the
      -- global relation: D has degree M + 2, while at j = 0: D * C(q_0) = sc 0 has deg <= M,
      -- so q_0 = 0 and sc 0 = 0! By strong induction on j, D * C(q_j) has deg 0 or M+2,
      -- forcing every sc j = 0.
      have hDdeg : D.natDegree = M + 2 := by
        have heq1 := hcoeff_eq (j0 + 1)
        simp only [Nat.add_sub_cancel] at heq1
        have h1 : 1 ≤ j0 + 1 := by omega
        rw [if_pos h1] at heq1
        have hle := (Polynomial.natDegree_add_le
          ((if 2 ≤ j0 + 1 then sc (j0 + 1 - 2) else 0) + Polynomial.X ^ 2 * sc j0)
          (sc (j0 + 1))).trans (max_le_max (Polynomial.natDegree_add_le _ _) le_rfl)
        have hmid_deg : (Polynomial.X ^ 2 * sc j0).natDegree = M + 2 := by
          rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hj0_ne,
            Polynomial.natDegree_X_pow, hj0_deg]
          omega
        have ha : (if 2 ≤ j0 + 1 then sc (j0 + 1 - 2) else 0).natDegree ≤ M := by
          split_ifs with h2
          · by_cases h0 : sc (j0 + 1 - 2) = 0
            · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le M
            · exact hsc_le _ h0
          · rw [Polynomial.natDegree_zero]; exact Nat.zero_le M
        have hc : (sc (j0 + 1)).natDegree ≤ M := by
          by_cases h0 : sc (j0 + 1) = 0
          · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le M
          · exact hsc_le _ h0
        have hrhs_le : (D * Polynomial.C (q.coeff (j0 + 1))).natDegree ≤ M + 2 := by
          rw [heq1]
          exact hle.trans (by omega)
        have hqne : q.coeff (j0 + 1) ≠ 0 := by
          intro h0
          simp only [h0, map_zero, mul_zero] at heq1
          have hsum : Polynomial.X ^ 2 * sc j0 =
              -((if 2 ≤ j0 + 1 then sc (j0 + 1 - 2) else 0) + sc (j0 + 1)) :=
            eq_neg_of_add_eq_zero_left (by linear_combination heq1.symm)
          have hd := congr_arg Polynomial.natDegree hsum
          rw [hmid_deg, Polynomial.natDegree_neg] at hd
          have hle2 := Polynomial.natDegree_add_le
            (if 2 ≤ j0 + 1 then sc (j0 + 1 - 2) else 0) (sc (j0 + 1))
          omega
        rw [Polynomial.natDegree_mul_C hqne] at hrhs_le
        omega
      -- Now for EVERY j > j0, sc j has degree < M (by maximality of j0 in Top),
      -- so at j = j0 + 2: RHS has degree < M + 2 = D.natDegree, hence q_{j0+2} = 0,
      -- forcing X^2 * sc(j0+1) = -(sc j0 + sc(j0+2)), giving deg(sc(j0+1)) = M - 2, etc..
      -- Better: prove by downward induction from s.natDegree + 1 that sc k = 0 for all k > j0?
      -- Even simpler: prove by induction on k that sc k = 0 for ALL k?
      -- Wait: if q = X^2 + 1 and s = 1? No, mK = X^2 + T^2 X + 1 does NOT divide X^2 + 1.
      -- Check: could D = X^2 + 1, q = 1? No, (X^2+1)*1 != mK*s.
      -- Induction on k using deg(D) = M + 2 forces every coefficient of q to vanish.
      -- Check at k = 1: D * C(q_1) = X^2 * sc 0 + sc 1 = sc 1; deg(sc 1) <= M < M + 2, so sc 1 = 0.
      -- Check by strong induction on k: assuming sc i = 0 for all i < k,
      -- D * C(q_k) = sc(k-2) + X^2 * sc(k-1) + sc k = sc k, whose deg <= M < M + 2, so sc k = 0.
      have hsc_all_zero : ∀ k : ℕ, sc k = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          have heqk := hcoeff_eq k
          have h1z : (if 2 ≤ k then sc (k - 2) else 0) = 0 := by
            split_ifs with h2
            · exact ih (k - 2) (by omega)
            · rfl
          have h2z : (if 1 ≤ k then Polynomial.X ^ 2 * sc (k - 1) else 0) = 0 := by
            split_ifs with h1
            · rw [ih (k - 1) (by omega), mul_zero]
            · rfl
          rw [h1z, h2z, zero_add, zero_add] at heqk
          by_cases hqk : q.coeff k = 0
          · simpa [hqk] using heqk.symm
          · have hd := congr_arg Polynomial.natDegree heqk
            rw [Polynomial.natDegree_mul_C hqk, hDdeg] at hd
            by_cases hsck : sc k = 0
            · exact hsck
            · linarith [hsc_le k hsck]
      exact hj0_ne (hsc_all_zero j0)
    have hcop : IsCoprime mK qK := hmK_irred.coprime_iff_not_dvd.mpr hnot_dvd
    rcases hcop with ⟨uK, vK, huv⟩
    -- Clear denominators of uK and vK in (prevField n)[X], then evaluate T -> t_n and X -> a_n.
    have hclear : ∀ w : K[X], ∃ D : (prevField n)[X], D ≠ 0 ∧ ∃ W : (prevField n)[X][X],
        Polynomial.C (algebraMap (prevField n)[X] K D) * w =
          Polynomial.map (algebraMap (prevField n)[X] K) W := by
      intro w
      refine Polynomial.induction_on' w ?_ ?_
      · rintro w₁ w₂ ⟨D₁, hD₁, W₁, hW₁⟩ ⟨D₂, hD₂, W₂, hW₂⟩
        refine ⟨D₁ * D₂, mul_ne_zero hD₁ hD₂,
          Polynomial.C D₂ * W₁ + Polynomial.C D₁ * W₂, ?_⟩
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_mul]
        linear_combination Polynomial.C (algebraMap (prevField n)[X] K D₂) * hW₁ +
          Polynomial.C (algebraMap (prevField n)[X] K D₁) * hW₂
      · intro k c
        rcases IsLocalization.surj (prevField n)[X]⁰ c with ⟨⟨fc, gc⟩, hfgc⟩
        have hgc : (gc : (prevField n)[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp gc.2
        refine ⟨gc, hgc, Polynomial.monomial k fc, ?_⟩
        rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, mul_comm, hfgc]
    rcases hclear uK with ⟨Du, hDu, U, hU⟩
    rcases hclear vK with ⟨Dv, hDv, V, hV⟩
    let Dtot : (prevField n)[X] := Du * Dv
    have hDtot0 : Dtot ≠ 0 := mul_ne_zero hDu hDv
    let evT : (prevField n)[X] →+* ℂ :=
      (Polynomial.aeval ((tSeq n : ℝ) : ℂ)).toRingHom
    let evTX : (prevField n)[X][X] →+* ℂ := Polynomial.eval₂RingHom evT (aSeq n)
    let mP : (prevField n)[X][X] :=
      Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2) * Polynomial.X + 1
    let qP : (prevField n)[X][X] := Polynomial.map Polynomial.C q
    have hidP : Polynomial.C Dv * U * mP + Polynomial.C Du * V * qP = Polynomial.C Dtot := by
      apply Polynomial.map_injective (algebraMap (prevField n)[X] K)
        (IsFractionRing.injective (prevField n)[X] K)
      have hmP : Polynomial.map (algebraMap (prevField n)[X] K) mP = mK := by
        simp [mP, mK, T]
      have hqP : Polynomial.map (algebraMap (prevField n)[X] K) qP = qK := by
        rw [Polynomial.map_map]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hmP, hqP,
        ← hU, ← hV, Dtot, map_mul]
      calc
        Polynomial.C (algebraMap (prevField n)[X] K Dv) *
            (Polynomial.C (algebraMap (prevField n)[X] K Du) * uK) * mK +
          Polynomial.C (algebraMap (prevField n)[X] K Du) *
            (Polynomial.C (algebraMap (prevField n)[X] K Dv) * vK) * qK
            = Polynomial.C (algebraMap (prevField n)[X] K Du) *
                Polynomial.C (algebraMap (prevField n)[X] K Dv) * (uK * mK + vK * qK) := by
            ring
        _ = Polynomial.C (algebraMap (prevField n)[X] K Du) *
              Polynomial.C (algebraMap (prevField n)[X] K Dv) := by rw [huv, mul_one]
    have hev_mP : evTX mP = 0 := by
      change Polynomial.eval₂ evT (aSeq n) mP = 0
      simp only [mP, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one]
      have ht : evT (Polynomial.X ^ 2) = ((tSeq n : ℝ) : ℂ) ^ 2 := by simp [evT]
      rw [ht]
      have hadd := aSeq_add_conj n
      have hmul := aSeq_mul_conj n
      linear_combination hadd * aSeq n - hmul
    have hev_qP : evTX qP = Polynomial.aeval (aSeq n) q := by
      change Polynomial.eval₂ evT (aSeq n) (Polynomial.map Polynomial.C q) = _
      rw [Polynomial.eval₂_map]
      have hcomp : evT.comp Polynomial.C = algebraMap (prevField n) ℂ := by ext c; simp [evT]
      rw [hcomp]
      rfl
    have _ := d
    refine fun hqev => ⟨Dtot, hDtot0, ?_⟩
    have h1 := congr_arg evTX hidP
    rw [map_add, map_mul (f := evTX) _ mP, map_mul (f := evTX) _ qP, hev_mP, hev_qP, hqev,
      mul_zero, mul_zero, add_zero] at h1
    simpa [evTX, evT] using h1.symm
  rcases hsub_alg p hp0 hp with ⟨r, hr0, hrev⟩
  exact hr0 (tSeq_transcendental n hrev)

private lemma qPt_mem_prevField [DecidableEq ℂ] {k n : ℕ} (hk : k < n)
    [DecidableEq (prevField n)] :
    ∃ R : (wCurve (prevField n)).Point,
      qPt k = mapWPoint (Algebra.ofId (prevField n) ℂ) R := by
  have ha : aSeq k ∈ prevField n := by
    dsimp [aSeq]
    exact (prevField n).div_mem
      ((prevField n).add_mem
        ((prevField n).neg_mem ((prevField n).pow_mem (tSeq_mem_prevField hk) 2))
        ((prevField n).mul_mem (I_mem_prevField n) (sSeq_mem_prevField hk)))
      (by norm_num)
  have hb : bSeq k ∈ prevField n := by
    dsimp [bSeq]
    exact (prevField n).mul_mem
      ((prevField n).mul_mem (I_mem_prevField n) (tSeq_mem_prevField hk)) ha
  have heq : (⟨bSeq k, hb⟩ : prevField n) ^ 2 =
      (⟨aSeq k, ha⟩ : prevField n) ^ 3 + ⟨aSeq k, ha⟩ := by
    ext
    exact bSeq_sq k
  exact ⟨WeierstrassCurve.Affine.Point.some _ _ (wCurve_nonsingular_of_eq heq), rfl⟩

private lemma qPt_linear_independent [DecidableEq ℂ] :
    ∀ (M : ℕ) (r : ℕ → ℤ),
      (∑ k ∈ Finset.range M, r k • qPt k) = 0 →
      ∀ k < M, r k = 0 := by
  intro M
  induction M with
  | zero => intro _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    intro r hsum
    rw [Finset.sum_range_succ] at hsum
    have hrn : r n = 0 := by
      by_contra hne
      let F := prevField n
      let _ : DecidableEq F := Classical.decEq F
      let liftPt : (wCurve F).Point →+ (wCurve ℂ).Point := mapWPoint (Algebra.ofId F ℂ)
      have hprev_in : ∃ R : (wCurve F).Point,
          (∑ k ∈ Finset.range n, r k • qPt k) = liftPt R := by
        have hchoose : ∀ k : Fin n, ∃ Rk : (wCurve F).Point, qPt k.1 = liftPt Rk :=
          fun k => qPt_mem_prevField k.2
        refine ⟨∑ k : Fin n, r k.1 • Classical.choose (hchoose k), ?_⟩
        rw [map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zsmul, ← Classical.choose_spec (hchoose k)]
      rcases hprev_in with ⟨R, hR⟩
      have hrel : r n • qPt n = liftPt (-R) := by
        rw [map_neg, ← hR]
        exact eq_neg_of_add_eq_zero_right hsum
      have habs : (r n).natAbs • qPt n =
          liftPt (if 0 ≤ r n then -R else R) := by
        rcases le_or_gt 0 (r n) with hpos | hneg
        · rw [if_pos hpos]
          have : ((r n).natAbs : ℤ) = r n := Int.natAbs_of_nonneg hpos
          rw [← natCast_zsmul, this, hrel]
        · rw [if_neg (not_le.mpr hneg)]
          have : ((r n).natAbs : ℤ) = -r n := Int.ofNat_natAbs_of_nonpos hneg.le
          rw [← natCast_zsmul, this, neg_zsmul, hrel, ← map_neg, neg_neg]
      have hm : 1 ≤ (r n).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
      exact transcendental_point_nsmul_not_in_subfield (bSeq_sq n)
        (fun _ hp => aSeq_transcendental n hp) hm (if 0 ≤ r n then -R else R) habs
    have hsum' : (∑ k ∈ Finset.range n, r k • qPt k) = 0 := by
      simpa [hrn] using hsum
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih r hsum' k hlt
    · exact hrn

private lemma qPt_tPt_relation [DecidableEq ℂ] (M : ℕ) (r : ℕ → ℤ) (rt : ℤ)
    (h : (∑ k ∈ Finset.range M, r k • qPt k) + rt • tPt = 0) :
    (∀ k < M, r k = 0) ∧ Even rt := by
  have h2 : (∑ k ∈ Finset.range M, (2 * r k) • qPt k) = 0 := by
    have := congr_arg (fun P : (wCurve ℂ).Point => P + P) h
    simp only [zero_add] at this
    have h2t : rt • tPt + rt • tPt = 0 := by
      rw [← add_zsmul, ← two_mul, mul_comm, mul_zsmul, two_zsmul, tPt_add_self, zsmul_zero]
    have hrew : (∑ k ∈ Finset.range M, r k • qPt k) + rt • tPt +
        ((∑ k ∈ Finset.range M, r k • qPt k) + rt • tPt) =
        (∑ k ∈ Finset.range M, (2 * r k) • qPt k) + (rt • tPt + rt • tPt) := by
      have hs : (∑ k ∈ Finset.range M, r k • qPt k) +
          (∑ k ∈ Finset.range M, r k • qPt k) =
          ∑ k ∈ Finset.range M, (2 * r k) • qPt k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← add_zsmul, two_mul]
      rw [← hs]
      abel
    rw [hrew, h2t, add_zero] at this
    exact this
  have hr0 : ∀ k < M, r k = 0 := fun k hk =>
    (mul_eq_zero.mp (qPt_linear_independent M (fun i => 2 * r i) h2 k hk)).resolve_left
      (by norm_num)
  have hsum0 : (∑ k ∈ Finset.range M, r k • qPt k) = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [hr0 k (Finset.mem_range.mp hk)]
  rw [hsum0, zero_add] at h
  exact ⟨hr0, (zsmul_tPt_eq_zero_iff rt).mp h⟩

end TranscendentalPoints

/-! ### Section 4: Dedekind coordinate rings `D₀ = ℝ[W]`, `E₀ = ℂ[W]`, ideals, and units -/

section CoordinateRings

private lemma cubic_X3_add_X_not_dvd_sq {F : Type*} [Field F] [CharZero F]
    {a b : F[X]} (hb : b ≠ 0) (hcop : IsCoprime a b)
    (hdvd : b ^ 2 ∣ a ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)) : IsUnit b := by
  by_contra hnu
  rcases UniqueFactorizationMonoid.exists_prime_factors b hb with ⟨f, hf, hfb⟩
  have hne : f ≠ 0 := by
    intro h0
    rw [h0, Multiset.prod_zero] at hfb
    exact hnu (hfb.isUnit isUnit_one)
  rcases Multiset.exists_mem_of_ne_zero hne with ⟨π, hπf⟩
  have hπ_prime : Prime π := hf π hπf
  have hπ_b : π ∣ b := (Multiset.dvd_prod hπf).trans hfb.dvd
  have hπ2_b2 : π ^ 2 ∣ b ^ 2 := pow_dvd_pow_of_dvd hπ_b 2
  have hπ_not_a : ¬ (π ∣ a) := by
    intro hπa
    rcases hcop with ⟨u, v, huv⟩
    have : π ∣ (1 : F[X]) := by
      rw [← huv]
      exact dvd_add (hπa.mul_left u) (hπ_b.mul_left v)
    exact hπ_prime.not_isUnit (isUnit_of_dvd_one this)
  have hπ2_cubic : π ^ 2 ∣ Polynomial.X ^ 3 + Polynomial.X := by
    have htot : π ^ 2 ∣ a ^ 2 * (Polynomial.X ^ 3 + Polynomial.X) := hπ2_b2.trans hdvd
    have hcop_πa : IsCoprime π a := hπ_prime.irreducible.coprime_iff_not_dvd.mpr hπ_not_a
    exact (hcop_πa.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left htot
  -- Differentiate: π ∣ gcd(X^3 + X, 3 X^2 + 1), which divides 2 X, hence 1.
  rcases hπ2_cubic with ⟨w, hw⟩
  have hderiv : π ∣ (3 * Polynomial.X ^ 2 + 1 : F[X]) := by
    have hd := congr_arg Polynomial.derivative hw
    have hlhs : Polynomial.derivative (Polynomial.X ^ 3 + Polynomial.X : F[X]) =
        3 * Polynomial.X ^ 2 + 1 := by
      rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      norm_num
      rfl
    have hrhs : Polynomial.derivative (π ^ 2 * w) =
        π * (2 * Polynomial.derivative π * w + π * Polynomial.derivative w) := by
      simp only [sq, Polynomial.derivative_mul]
      ring
    rw [hlhs, hrhs] at hd
    exact ⟨_, hd⟩
  have hπ_cubic : π ∣ Polynomial.X ^ 3 + Polynomial.X :=
    ⟨π * w, by rw [← mul_assoc, ← sq, hw]⟩
  have hπ_2X : π ∣ (2 * Polynomial.X : F[X]) := by
    have : (2 * Polynomial.X : F[X]) =
        3 * (Polynomial.X ^ 3 + Polynomial.X) - Polynomial.X * (3 * Polynomial.X ^ 2 + 1) := by
      ring
    rw [this]
    exact dvd_sub (hπ_cubic.mul_left 3) (hderiv.mul_left Polynomial.X)
  have hπ_X : π ∣ (Polynomial.X : F[X]) := by
    rcases hπ_prime.dvd_or_dvd hπ_2X with h2 | hX
    · exfalso
      apply hπ_prime.not_isUnit
      rcases h2 with ⟨c, hc⟩
      refine isUnit_of_dvd_one ⟨c * Polynomial.C (2 : F)⁻¹, ?_⟩
      calc
        (1 : F[X]) = (2 : F[X]) * Polynomial.C (2 : F)⁻¹ := by
          rw [← Polynomial.C_ofNat, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
        _ = π * (c * Polynomial.C (2 : F)⁻¹) := by rw [hc, mul_assoc]
    · exact hX
  have hπ_1 : π ∣ (1 : F[X]) := by
    have : (1 : F[X]) = (3 * Polynomial.X ^ 2 + 1) - 3 * Polynomial.X * Polynomial.X := by ring
    rw [this]
    exact dvd_sub hderiv (hπ_X.mul_left (3 * Polynomial.X))
  exact hπ_prime.not_isUnit (isUnit_of_dvd_one hπ_1)

private noncomputable instance wCoord_isDedekindDomain (F : Type*) [Field F] [CharZero F] :
    IsDedekindDomain (wCurve F).CoordinateRing := by
  let A := (wCurve F).CoordinateRing
  let K := (wCurve F).FunctionField
  let B := WeierstrassCurve.Affine.CoordinateRing.basis (wCurve F)
  let y : A := AdjoinRoot.root (wCurve F).polynomial
  have hpoly : (wCurve F).polynomial =
      Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.X) := by
    simp [WeierstrassCurve.Affine.polynomial, wCurve]
  have hy_sq : y ^ 2 = algebraMap F[X] A (Polynomial.X ^ 3 + Polynomial.X) := by
    have h0 : AdjoinRoot.mk (wCurve F).polynomial
        (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.X)) = 0 := by
      rw [← hpoly]; exact AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
    exact sub_eq_zero.mp h0
  have hB0 : B 0 = 1 := by simp [B, WeierstrassCurve.Affine.CoordinateRing.basis_apply]
  have hB1 : B 1 = y := by simp [B, y, WeierstrassCurve.Affine.CoordinateRing.basis_apply]
  have hrepr : ∀ z : A, z = algebraMap F[X] A (B.repr z 0) +
      algebraMap F[X] A (B.repr z 1) * y := fun z => by
    have h := (B.sum_repr z).symm
    rw [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one] at h
    exact h
  have hrepr_unique : ∀ p q : F[X],
      algebraMap F[X] A p + algebraMap F[X] A q * y = 0 → p = 0 ∧ q = 0 := by
    intro p q h0
    have heq : ∑ i : Fin 2, (![p, q] i) • B i = 0 := by
      rw [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
      exact h0
    have hli := Fintype.linearIndependent_iff.mp B.linearIndependent ![p, q] heq
    exact ⟨hli 0, hli 1⟩
  let conjY : A →+* A :=
    AdjoinRoot.lift (algebraMap F[X] A) (-y) (by
      have h1 : Polynomial.eval₂ (algebraMap F[X] A) (-y)
          (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.X)) = 0 := by
        simp [hy_sq]
      rwa [← hpoly] at h1)
  have hconjY : ∀ p q : F[X], conjY (algebraMap F[X] A p + algebraMap F[X] A q * y) =
      algebraMap F[X] A p - algebraMap F[X] A q * y := by
    intro p q
    have h1 : conjY (algebraMap F[X] A p) = algebraMap F[X] A p := AdjoinRoot.lift_of _
    have h2 : conjY (algebraMap F[X] A q) = algebraMap F[X] A q := AdjoinRoot.lift_of _
    have h3 : conjY y = -y := AdjoinRoot.lift_root _
    rw [map_add, map_mul, h1, h2, h3]
    ring
  have hnorm : ∀ p q : F[X],
      (algebraMap F[X] A p + algebraMap F[X] A q * y) *
        conjY (algebraMap F[X] A p + algebraMap F[X] A q * y) =
        algebraMap F[X] A (p ^ 2 - q ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)) := by
    intro p q
    rw [hconjY]
    calc
      (algebraMap F[X] A p + algebraMap F[X] A q * y) *
          (algebraMap F[X] A p - algebraMap F[X] A q * y)
          = (algebraMap F[X] A p) ^ 2 - (algebraMap F[X] A q) ^ 2 * y ^ 2 := by ring
      _ = algebraMap F[X] A (p ^ 2 - q ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)) := by
          rw [hy_sq, map_sub, map_pow, map_mul, map_pow]
  have hnoeth : IsNoetherianRing A :=
    Ideal.Quotient.isNoetherianRing _
  have _ : Module.Finite F[X] A := Module.Finite.of_basis B
  have _ : Algebra.IsIntegral F[X] A := Algebra.IsIntegral.of_finite F[X] A
  have hdim : Ring.DimensionLEOne A :=
    { maximalOfPrime := fun {P} hP0 hPp => by
        let p0 : Ideal F[X] := P.comap (algebraMap F[X] A)
        have _ : p0.IsPrime := hPp.comap (algebraMap F[X] A)
        have hp0_ne : p0 ≠ ⊥ := by
          rcases Submodule.exists_mem_ne_zero_of_ne_bot hP0 with ⟨z, hzP, hz0⟩
          let p := B.repr z 0
          let q := B.repr z 1
          have hz_eq : z = algebraMap F[X] A p + algebraMap F[X] A q * y := hrepr z
          have hn_mem : p ^ 2 - q ^ 2 * (Polynomial.X ^ 3 + Polynomial.X) ∈ p0 := by
            change algebraMap F[X] A _ ∈ P
            rw [← hnorm p q, ← hz_eq]
            exact P.mul_mem_right _ hzP
          have hn_ne : p ^ 2 - q ^ 2 * (Polynomial.X ^ 3 + Polynomial.X) ≠ 0 := by
            intro hn0
            have hmul0 : z * conjY z = 0 := by
              rw [hz_eq, hnorm, hn0, map_zero]
            rcases mul_eq_zero.mp hmul0 with h1 | h2
            · exact hz0 h1
            · rw [hz_eq, hconjY, sub_eq_add_neg, ← neg_mul, ← map_neg] at h2
              rcases hrepr_unique p (-q) h2 with ⟨hp0, hnq0⟩
              have hq0 : q = 0 := neg_eq_zero.mp hnq0
              exact hz0 (by rw [hz_eq, hp0, hq0, map_zero, zero_mul, add_zero])
          intro hbot
          exact hn_ne (by simpa [hbot] using hn_mem)
        have hp0m : p0.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp0_ne
        exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := F[X]) P hp0m }
  refine (isDedekindDomain_iff A K).mpr ⟨inferInstance, hnoeth, hdim, ?_⟩
  intro α hα
  have hα_int : IsIntegral F[X] α := isIntegral_trans _ hα
  rcases IsLocalization.surj A⁰ α with ⟨⟨z, w⟩, hzw⟩
  have hw0 : (w : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp w.2
  let pw := B.repr (w : A) 0
  let qw := B.repr (w : A) 1
  let d : F[X] := pw ^ 2 - qw ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)
  have hwd : (w : A) * conjY (w : A) = algebraMap F[X] A d := by
    have hw_eq := hrepr (w : A)
    conv_lhs => rw [hw_eq]
    exact hnorm pw qw
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hwd
    have hcw0 : conjY (w : A) = 0 := (mul_eq_zero.mp hwd).resolve_left hw0
    have hw_eq := hrepr (w : A)
    rw [hw_eq, hconjY, sub_eq_add_neg, ← neg_mul, ← map_neg] at hcw0
    rcases hrepr_unique pw (-qw) hcw0 with ⟨h1, h2⟩
    dsimp only [pw, qw] at h1 h2
    exact hw0 (by rw [hw_eq, h1, neg_eq_zero.mp h2, map_zero, zero_mul, add_zero])
  let num : A := z * conjY (w : A)
  let pn : F[X] := B.repr num 0
  let qn : F[X] := B.repr num 1
  have hαd : α * algebraMap A K (algebraMap F[X] A d) =
      algebraMap A K (algebraMap F[X] A pn) +
        algebraMap A K (algebraMap F[X] A qn) * algebraMap A K y := by
    rw [← hwd, map_mul, ← mul_assoc, hzw, ← map_mul]
    have hnum : num = algebraMap F[X] A pn + algebraMap F[X] A qn * y := hrepr num
    change algebraMap A K num = _
    rw [hnum, map_add, map_mul]
  have hdK : algebraMap A K (algebraMap F[X] A d) ≠ 0 := by
    intro h0
    have hdA : algebraMap F[X] A d = 0 := IsFractionRing.injective A K (by simpa using h0)
    exact hd0 ((FaithfulSMul.algebraMap_injective F[X] A) (by simpa using hdA))
  -- Conjugation on K preserves integrality over F[X].
  have hconjY_inj : Function.Injective conjY := by
    intro z₁ z₂ h
    have hsub : conjY (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
    rw [hrepr (z₁ - z₂), hconjY, sub_eq_add_neg, ← neg_mul, ← map_neg] at hsub
    rcases hrepr_unique _ _ hsub with ⟨h1, h2⟩
    have hz12 : z₁ - z₂ = 0 := by
      rw [hrepr (z₁ - z₂), h1, neg_eq_zero.mp h2, map_zero, zero_mul, add_zero]
    exact sub_eq_zero.mp hz12
  let σK : K →+* K := IsFractionRing.map hconjY_inj
  have hσK_fix : ∀ f : F[X], σK (algebraMap A K (algebraMap F[X] A f)) =
      algebraMap A K (algebraMap F[X] A f) := by
    intro f
    dsimp only [σK, IsFractionRing.map]
    rw [IsLocalization.map_eq]
    congr 1
    exact AdjoinRoot.lift_of _
  have hσK_y : σK (algebraMap A K y) = -algebraMap A K y := by
    dsimp only [σK, IsFractionRing.map]
    rw [IsLocalization.map_eq, ← map_neg]
    congr 1
    exact AdjoinRoot.lift_root _
  have hσα_int : IsIntegral F[X] (σK α) := by
    rcases hα_int with ⟨P, hPm, hPev⟩
    refine ⟨P, hPm, ?_⟩
    have := congr_arg σK hPev
    rw [map_zero] at this
    rw [Polynomial.eval₂_eq_sum_range] at this ⊢
    rw [map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    congr 1
    exact (hσK_fix (P.coeff i)).symm
  have htrace_int : IsIntegral F[X] (α + σK α) := hα_int.add hσα_int
  have hnorm_int : IsIntegral F[X] (α * σK α) := hα_int.mul hσα_int
  have hσαd : σK α * algebraMap A K (algebraMap F[X] A d) =
      algebraMap A K (algebraMap F[X] A pn) -
        algebraMap A K (algebraMap F[X] A qn) * algebraMap A K y := by
    have := congr_arg σK hαd
    rw [map_mul, hσK_fix d, map_add, map_mul, hσK_fix pn, hσK_fix qn, hσK_y] at this
    linear_combination this
  have hdvd_of_int : ∀ numF denF : F[X], denF ≠ 0 → ∀ β : K,
      IsIntegral F[X] β →
      β * algebraMap A K (algebraMap F[X] A denF) =
        algebraMap A K (algebraMap F[X] A numF) →
      denF ∣ numF := by
    intro numF denF hdenF β hβ hβeq
    let FX := FractionRing F[X]
    let γ : FX := algebraMap F[X] FX numF / algebraMap F[X] FX denF
    have hdenFX : algebraMap F[X] FX denF ≠ 0 := fun h =>
      hdenF (IsFractionRing.injective F[X] FX (by simpa using h))
    have hinjFK : Function.Injective (algebraMap F[X] K) :=
      (IsFractionRing.injective A K).comp (FaithfulSMul.algebraMap_injective F[X] A)
    let ιFK : FX →+* K := IsFractionRing.lift hinjFK
    have hιγ : ιFK γ = β := by
      apply mul_right_cancel₀ (show algebraMap F[X] K denF ≠ 0 from
        fun h => hdenF (hinjFK (by simpa using h)))
      have h1 : ιFK (γ * algebraMap F[X] FX denF) = ιFK (algebraMap F[X] FX numF) := by
        congr 1
        exact div_mul_cancel₀ _ hdenFX
      rw [map_mul, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at h1
      exact h1.trans hβeq.symm
    have hγ_int : IsIntegral F[X] γ := by
      rcases hβ with ⟨P, hPm, hPev⟩
      refine ⟨P, hPm, ιFK.injective ?_⟩
      rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum]
      rw [← hPev, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hιγ, IsFractionRing.lift_algebraMap]
    rcases (isIntegrallyClosed_iff FX).mp
      (inferInstance : IsIntegrallyClosed F[X]) hγ_int with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply IsFractionRing.injective F[X] FX
    rw [map_mul, hq, mul_comm]
    exact (div_mul_cancel₀ _ hdenFX).symm
  have hd_2pn : d ∣ 2 * pn := by
    refine hdvd_of_int (2 * pn) d hd0 (α + σK α) htrace_int ?_
    rw [add_mul, hαd, hσαd, map_mul, map_ofNat, map_mul, map_ofNat]
    ring
  have hd_pn : d ∣ pn := by
    rcases hd_2pn with ⟨fp, hfp⟩
    refine ⟨Polynomial.C (2 : F)⁻¹ * fp, ?_⟩
    calc
      pn = Polynomial.C (2 : F)⁻¹ * (2 * pn) := by
        rw [← mul_assoc, ← Polynomial.C_ofNat, ← map_mul, inv_mul_cancel₀ two_ne_zero,
          map_one, one_mul]
      _ = d * (Polynomial.C (2 : F)⁻¹ * fp) := by rw [hfp]; ring
  rcases hd_pn with ⟨fp, hfp⟩
  have hd2_norm : d ^ 2 ∣ pn ^ 2 - qn ^ 2 * (Polynomial.X ^ 3 + Polynomial.X) := by
    refine hdvd_of_int _ (d ^ 2) (pow_ne_zero 2 hd0) (α * σK α) hnorm_int ?_
    have hm : (α * algebraMap A K (algebraMap F[X] A d)) *
        (σK α * algebraMap A K (algebraMap F[X] A d)) =
        algebraMap A K (algebraMap F[X] A
          (pn ^ 2 - qn ^ 2 * (Polynomial.X ^ 3 + Polynomial.X))) := by
      rw [hαd, hσαd]
      have hyK : (algebraMap A K y) ^ 2 =
          algebraMap A K (algebraMap F[X] A (Polynomial.X ^ 3 + Polynomial.X)) := by
        rw [← map_pow, hy_sq]
      calc
        (algebraMap A K (algebraMap F[X] A pn) +
            algebraMap A K (algebraMap F[X] A qn) * algebraMap A K y) *
          (algebraMap A K (algebraMap F[X] A pn) -
            algebraMap A K (algebraMap F[X] A qn) * algebraMap A K y)
            = (algebraMap A K (algebraMap F[X] A pn)) ^ 2 -
              (algebraMap A K (algebraMap F[X] A qn)) ^ 2 * (algebraMap A K y) ^ 2 := by ring
        _ = _ := by
            rw [hyK]
            simp [map_sub, map_pow, map_mul]
    rw [map_pow, map_pow]
    linear_combination hm
  have hd2_qn : d ^ 2 ∣ qn ^ 2 * (Polynomial.X ^ 3 + Polynomial.X) := by
    have h1 : d ^ 2 ∣ pn ^ 2 := by rw [hfp]; exact ⟨fp ^ 2, by ring⟩
    have : qn ^ 2 * (Polynomial.X ^ 3 + Polynomial.X) =
        pn ^ 2 - (pn ^ 2 - qn ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)) := by ring
    rw [this]
    exact dvd_sub h1 hd2_norm
  have hd_qn : d ∣ qn := by
    by_cases hqn0 : qn = 0
    · simp [hqn0]
    · let _ : DecidableEq F := Classical.decEq F
      let g : F[X] := EuclideanDomain.gcd qn d
      have hg_qn : g ∣ qn := EuclideanDomain.gcd_dvd_left qn d
      have hg_d : g ∣ d := EuclideanDomain.gcd_dvd_right qn d
      rcases hg_qn with ⟨a, ha⟩
      rcases hg_d with ⟨b, hb⟩
      have hg0 : g ≠ 0 := fun h0 => hd0 (by simp [hb, h0])
      have hb0 : b ≠ 0 := fun h0 => hd0 (by simp [hb, h0])
      have hcop : IsCoprime a b := by
        refine EuclideanDomain.isCoprime_of_dvd (fun ⟨ha0, hb0'⟩ => hb0 hb0') ?_
        intro z hz hnu hza hzb
        have hzg : z * g ∣ g :=
          EuclideanDomain.dvd_gcd
            (by rw [ha, mul_comm g a]; exact mul_dvd_mul_right hza g)
            (by rw [hb, mul_comm g b]; exact mul_dvd_mul_right hzb g)
        rcases hzg with ⟨c, hc⟩
        have hzc : z * c = 1 := mul_left_cancel₀ hg0 (by linear_combination -hc)
        exact absurd (IsUnit.of_mul_eq_one c hzc) (by assumption)
      have hb2_dvd : b ^ 2 ∣ a ^ 2 * (Polynomial.X ^ 3 + Polynomial.X) := by
        rcases hd2_qn with ⟨c, hc⟩
        refine ⟨c, mul_left_cancel₀ (pow_ne_zero 2 hg0) ?_⟩
        calc
          g ^ 2 * (a ^ 2 * (Polynomial.X ^ 3 + Polynomial.X))
              = (g * a) ^ 2 * (Polynomial.X ^ 3 + Polynomial.X) := by ring
          _ = qn ^ 2 * (Polynomial.X ^ 3 + Polynomial.X) := by rw [← ha]
          _ = (g * b) ^ 2 * c := by rw [hc, hb]
          _ = g ^ 2 * (b ^ 2 * c) := by ring
      have hbu : IsUnit b := cubic_X3_add_X_not_dvd_sq hb0 hcop hb2_dvd
      rcases hbu with ⟨bu, rfl⟩
      exact ⟨↑bu⁻¹ * a, by rw [ha, hb]; simp [mul_assoc]⟩
  rcases hd_qn with ⟨fq, hfq⟩
  refine ⟨algebraMap F[X] A fp + algebraMap F[X] A fq * y, ?_⟩
  apply mul_right_cancel₀ hdK
  rw [hαd, hfp, hfq]
  simp only [map_add, map_mul]
  ring

private abbrev D0 : Type := (wCurve ℝ).CoordinateRing
private abbrev E0 : Type := (wCurve ℂ).CoordinateRing

private noncomputable def iE0 : E0 := algebraMap ℂ E0 Complex.I
private noncomputable def xD0 : D0 := algebraMap ℝ[X] D0 Polynomial.X
private noncomputable def yD0 : D0 := AdjoinRoot.root (wCurve ℝ).polynomial
private noncomputable def xE0 : E0 := algebraMap ℂ[X] E0 Polynomial.X
private noncomputable def yE0 : E0 := AdjoinRoot.root (wCurve ℂ).polynomial

private lemma iE0_sq : iE0 ^ 2 = -1 := by
  rw [iE0, ← map_pow, Complex.I_sq, map_neg, map_one]

private lemma wCurve_poly_eq (F : Type*) [Field F] :
    (wCurve F).polynomial =
      Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.X) := by
  simp [WeierstrassCurve.Affine.polynomial, wCurve]

private lemma yE0_sq : yE0 ^ 2 = xE0 ^ 3 + xE0 := by
  have h0 : AdjoinRoot.mk (wCurve ℂ).polynomial
      (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.X)) = 0 := by
    rw [← wCurve_poly_eq ℂ]; exact AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
  have h1 := sub_eq_zero.mp h0
  simpa [yE0, xE0, map_add, map_pow] using h1

private lemma yD0_sq : yD0 ^ 2 = xD0 ^ 3 + xD0 := by
  have h0 : AdjoinRoot.mk (wCurve ℝ).polynomial
      (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.X)) = 0 := by
    rw [← wCurve_poly_eq ℝ]; exact AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
  have h1 := sub_eq_zero.mp h0
  simpa [yD0, xD0, map_add, map_pow] using h1

private noncomputable def iota0 : D0 →+* E0 :=
  AdjoinRoot.lift ((algebraMap ℂ[X] E0).comp (Polynomial.mapRingHom Complex.ofRealHom)) yE0 (by
    have h1 : Polynomial.eval₂
        ((algebraMap ℂ[X] E0).comp (Polynomial.mapRingHom Complex.ofRealHom)) yE0
        (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.X)) = 0 := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change yE0 ^ 2 - algebraMap ℂ[X] E0
        ((Polynomial.X ^ 3 + Polynomial.X : ℝ[X]).map Complex.ofRealHom) = 0
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, map_add, map_pow]
      exact sub_eq_zero.mpr yE0_sq
    rwa [← wCurve_poly_eq ℝ] at h1)

private lemma iota0_mk (P : Polynomial ℝ[X]) :
    iota0 (AdjoinRoot.mk (wCurve ℝ).polynomial P) =
      AdjoinRoot.mk (wCurve ℂ).polynomial
        (P.map (Polynomial.mapRingHom Complex.ofRealHom)) := by
  refine Polynomial.induction_on' P
    (fun P₁ P₂ h₁ h₂ => by simp [map_add, h₁, h₂]) fun k p => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    map_mul, map_pow]
  dsimp only [iota0]
  rw [AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  rfl

private lemma iota0_injective : Function.Injective iota0 := by
  refine (RingHom.injective_iff_ker_eq_bot iota0).mpr (eq_bot_iff.mpr fun z hz => ?_)
  let BR := WeierstrassCurve.Affine.CoordinateRing.basis (wCurve ℝ)
  let BC := WeierstrassCurve.Affine.CoordinateRing.basis (wCurve ℂ)
  let p := BR.repr z 0
  let q := BR.repr z 1
  have hz_eq : z = algebraMap ℝ[X] D0 p + algebraMap ℝ[X] D0 q * yD0 := by
    have h := (BR.sum_repr z).symm
    rw [Fin.sum_univ_two] at h
    simpa [BR, p, q, yD0, WeierstrassCurve.Affine.CoordinateRing.basis_apply,
      Algebra.smul_def] using h
  have hiz : ∑ i : Fin 2,
      (![p.map Complex.ofRealHom, q.map Complex.ofRealHom] i) • BC i = 0 := by
    have h0 : iota0 z = 0 := hz
    rw [hz_eq, map_add, map_mul] at h0
    have hp : iota0 (algebraMap ℝ[X] D0 p) = algebraMap ℂ[X] E0 (p.map Complex.ofRealHom) := by
      simp [iota0]
    have hq : iota0 (algebraMap ℝ[X] D0 q) = algebraMap ℂ[X] E0 (q.map Complex.ofRealHom) := by
      simp [iota0]
    have hy : iota0 yD0 = yE0 := AdjoinRoot.lift_root _
    rw [hp, hq, hy] at h0
    rw [Fin.sum_univ_two]
    simpa [BC, yE0, WeierstrassCurve.Affine.CoordinateRing.basis_apply, Algebra.smul_def] using h0
  have hli := Fintype.linearIndependent_iff.mp BC.linearIndependent _ hiz
  have hp0 : p = 0 :=
    (Polynomial.map_eq_zero_iff Complex.ofReal_injective).mp (hli 0)
  have hq0 : q = 0 :=
    (Polynomial.map_eq_zero_iff Complex.ofReal_injective).mp (hli 1)
  rw [hz_eq, hp0, hq0, map_zero, zero_mul, add_zero]
  rfl

private noncomputable def sigma0Hom : E0 →+* E0 :=
  AdjoinRoot.lift ((algebraMap ℂ[X] E0).comp (Polynomial.mapRingHom conjC)) yE0 (by
    have h1 : Polynomial.eval₂
        ((algebraMap ℂ[X] E0).comp (Polynomial.mapRingHom conjC)) yE0
        (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.X)) = 0 := by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change yE0 ^ 2 - algebraMap ℂ[X] E0
        ((Polynomial.X ^ 3 + Polynomial.X : ℂ[X]).map conjC) = 0
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, map_add, map_pow]
      exact sub_eq_zero.mpr yE0_sq
    rwa [← wCurve_poly_eq ℂ] at h1)

private lemma sigma0Hom_mk (P : Polynomial ℂ[X]) :
    sigma0Hom (AdjoinRoot.mk (wCurve ℂ).polynomial P) =
      AdjoinRoot.mk (wCurve ℂ).polynomial
        (P.map (Polynomial.mapRingHom conjC)) := by
  refine Polynomial.induction_on' P
    (fun P₁ P₂ h₁ h₂ => by simp [map_add, h₁, h₂]) fun k p => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    map_mul, map_pow]
  dsimp only [sigma0Hom]
  rw [AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  rfl

private lemma sigma0Hom_invol (z : E0) : sigma0Hom (sigma0Hom z) = z := by
  induction z using AdjoinRoot.induction_on with
  | ih P =>
    rw [sigma0Hom_mk, sigma0Hom_mk, Polynomial.map_map]
    have hid : (Polynomial.mapRingHom conjC).comp (Polynomial.mapRingHom conjC) =
        RingHom.id ℂ[X] := by
      ext c <;> simp
    rw [hid, Polynomial.map_id]

private noncomputable def sigma0 : E0 ≃+* E0 :=
  { sigma0Hom with
    invFun := sigma0Hom
    left_inv := sigma0Hom_invol
    right_inv := sigma0Hom_invol }

private lemma iota0_ofReal (r : ℝ) : iota0 (algebraMap ℝ D0 r) = algebraMap ℂ E0 (r : ℂ) := by
  change iota0 (AdjoinRoot.mk _ (Polynomial.C (Polynomial.C r))) =
    AdjoinRoot.mk _ (Polynomial.C (Polynomial.C (r : ℂ)))
  rw [iota0_mk]
  simp

private lemma iota0_xD0 : iota0 xD0 = xE0 := by
  change iota0 (AdjoinRoot.mk _ (Polynomial.C Polynomial.X)) =
    AdjoinRoot.mk _ (Polynomial.C Polynomial.X)
  rw [iota0_mk]
  simp

private lemma iota0_yD0 : iota0 yD0 = yE0 := by
  change iota0 (AdjoinRoot.mk _ Polynomial.X) = AdjoinRoot.mk _ Polynomial.X
  rw [iota0_mk]
  simp

private lemma sigma0_iota0 (d : D0) : sigma0 (iota0 d) = iota0 d := by
  induction d using AdjoinRoot.induction_on with
  | ih P =>
    change sigma0Hom (iota0 (AdjoinRoot.mk _ P)) = _
    rw [iota0_mk, sigma0Hom_mk, Polynomial.map_map]
    have hcomp : (Polynomial.mapRingHom conjC).comp (Polynomial.mapRingHom Complex.ofRealHom) =
        Polynomial.mapRingHom Complex.ofRealHom := by
      ext r <;> simp
    rw [hcomp]

private lemma sigma0_algC (c : ℂ) : sigma0 (algebraMap ℂ E0 c) = algebraMap ℂ E0 (conjC c) := by
  change sigma0Hom (AdjoinRoot.mk _ (Polynomial.C (Polynomial.C c))) =
    AdjoinRoot.mk _ (Polynomial.C (Polynomial.C (conjC c)))
  rw [sigma0Hom_mk]
  simp

private lemma sigma0_iE0 : sigma0 iE0 = -iE0 := by
  rw [iE0, sigma0_algC, Complex.conj_I, map_neg]

private lemma sigma0_xE0 : sigma0 xE0 = xE0 := by
  rw [← iota0_xD0, sigma0_iota0]

private lemma sigma0_yE0 : sigma0 yE0 = yE0 := by
  rw [← iota0_yD0, sigma0_iota0]

private lemma E0_decomp (z : E0) : ∃ a b : D0, z = iota0 a + iota0 b * iE0 := by
  have hpoly : ∀ p : ℂ[X], ∃ p₁ p₂ : ℝ[X],
      p = p₁.map Complex.ofRealHom + p₂.map Complex.ofRealHom * Polynomial.C Complex.I := by
    intro p
    refine ⟨∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff k).re * Polynomial.X ^ k,
      ∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff k).im * Polynomial.X ^ k, ?_⟩
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_map,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    by_cases hk : k < p.natDegree + 1
    · rw [if_pos hk, if_pos hk]
      exact (Complex.re_add_im (p.coeff k)).symm
    · have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [if_neg hk, if_neg hk, h0]
      simp
  let B := WeierstrassCurve.Affine.CoordinateRing.basis (wCurve ℂ)
  have hz : z = algebraMap ℂ[X] E0 (B.repr z 0) +
      algebraMap ℂ[X] E0 (B.repr z 1) * yE0 := by
    have h := (B.sum_repr z).symm
    rw [Fin.sum_univ_two] at h
    simpa [B, yE0, WeierstrassCurve.Affine.CoordinateRing.basis_apply, Algebra.smul_def] using h
  rcases hpoly (B.repr z 0) with ⟨p₁, p₂, hp⟩
  rcases hpoly (B.repr z 1) with ⟨q₁, q₂, hq⟩
  have hmapR : ∀ r : ℝ[X], algebraMap ℂ[X] E0 (r.map Complex.ofRealHom) =
      iota0 (algebraMap ℝ[X] D0 r) := by
    intro r
    change AdjoinRoot.mk _ (Polynomial.C (r.map Complex.ofRealHom)) =
      iota0 (AdjoinRoot.mk _ (Polynomial.C r))
    rw [iota0_mk]
    simp [Polynomial.mapRingHom]
  refine ⟨algebraMap ℝ[X] D0 p₁ + algebraMap ℝ[X] D0 q₁ * yD0,
    algebraMap ℝ[X] D0 p₂ + algebraMap ℝ[X] D0 q₂ * yD0, ?_⟩
  have hCI : algebraMap ℂ[X] E0 (Polynomial.C Complex.I) = iE0 := rfl
  rw [hz, hp, hq]
  simp only [map_add, map_mul, hmapR, hCI, iota0_yD0]
  ring

private lemma E0_units_eq_C (u : E0ˣ) : ∃ c : ℂ, c ≠ 0 ∧ (u : E0) = algebraMap ℂ E0 c := by
  let B := WeierstrassCurve.Affine.CoordinateRing.basis (wCurve ℂ)
  have hrepr : ∀ z : E0, z = algebraMap ℂ[X] E0 (B.repr z 0) +
      algebraMap ℂ[X] E0 (B.repr z 1) * yE0 := fun z => by
    have h := (B.sum_repr z).symm
    rw [Fin.sum_univ_two] at h
    simpa [B, yE0, WeierstrassCurve.Affine.CoordinateRing.basis_apply, Algebra.smul_def] using h
  let conjY : E0 →+* E0 :=
    AdjoinRoot.lift (algebraMap ℂ[X] E0) (-yE0) (by
      have h1 : Polynomial.eval₂ (algebraMap ℂ[X] E0) (-yE0)
          (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 + Polynomial.X)) = 0 := by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, neg_sq,
          map_add, map_pow]
        exact sub_eq_zero.mpr yE0_sq
      rwa [← wCurve_poly_eq ℂ] at h1)
  have hnorm : ∀ z : E0, z * conjY z = algebraMap ℂ[X] E0
      ((B.repr z 0) ^ 2 - (B.repr z 1) ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)) := by
    intro z
    conv_lhs => rw [hrepr z]
    have h1 : conjY (algebraMap ℂ[X] E0 (B.repr z 0)) = algebraMap ℂ[X] E0 (B.repr z 0) :=
      AdjoinRoot.lift_of _
    have h2 : conjY (algebraMap ℂ[X] E0 (B.repr z 1)) = algebraMap ℂ[X] E0 (B.repr z 1) :=
      AdjoinRoot.lift_of _
    have h3 : conjY yE0 = -yE0 := AdjoinRoot.lift_root _
    rw [map_add, map_mul, h1, h2, h3]
    calc
      (algebraMap ℂ[X] E0 (B.repr z 0) + algebraMap ℂ[X] E0 (B.repr z 1) * yE0) *
          (algebraMap ℂ[X] E0 (B.repr z 0) + algebraMap ℂ[X] E0 (B.repr z 1) * -yE0)
          = (algebraMap ℂ[X] E0 (B.repr z 0)) ^ 2 -
            (algebraMap ℂ[X] E0 (B.repr z 1)) ^ 2 * yE0 ^ 2 := by ring
      _ = _ := by simp [yE0_sq, xE0, map_sub, map_pow, map_mul, map_add]
  let p := B.repr (u : E0) 0
  let q := B.repr (u : E0) 1
  let nu : ℂ[X] := p ^ 2 - q ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)
  let nv : ℂ[X] := (B.repr (↑u⁻¹ : E0) 0) ^ 2 -
    (B.repr (↑u⁻¹ : E0) 1) ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)
  have hnu_unit : IsUnit nu := by
    refine IsUnit.of_mul_eq_one nv ?_
    apply FaithfulSMul.algebraMap_injective ℂ[X] E0
    rw [map_mul, map_one, ← hnorm (u : E0), ← hnorm (↑u⁻¹ : E0)]
    calc
      (u : E0) * conjY (u : E0) * ((↑u⁻¹ : E0) * conjY (↑u⁻¹ : E0))
          = ((u : E0) * (↑u⁻¹ : E0)) * conjY ((u : E0) * (↑u⁻¹ : E0)) := by
          rw [map_mul]
          ring
      _ = 1 := by simp
  have hnu_deg : nu.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hnu_unit
  have hcub_deg : (Polynomial.X ^ 3 + Polynomial.X : ℂ[X]).natDegree = 3 := by
    compute_degree!
  have hcub_ne : (Polynomial.X ^ 3 + Polynomial.X : ℂ[X]) ≠ 0 := by
    intro h
    simp [h] at hcub_deg
  have hq0 : q = 0 := by
    by_contra hqne
    have hqdeg : (q ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)).natDegree = 2 * q.natDegree + 3 := by
      rw [Polynomial.natDegree_mul (pow_ne_zero 2 hqne) hcub_ne,
        Polynomial.natDegree_pow, hcub_deg]
    have hpdeg : (p ^ 2).natDegree = 2 * p.natDegree := Polynomial.natDegree_pow p 2
    have hne_deg : (p ^ 2).natDegree ≠ (q ^ 2 * (Polynomial.X ^ 3 + Polynomial.X)).natDegree := by
      omega
    have hmax : nu.natDegree = max (2 * p.natDegree) (2 * q.natDegree + 3) := by
      dsimp [nu]
      rw [sub_eq_add_neg]
      rcases lt_or_gt_of_ne hne_deg with hlt | hgt
      · rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rwa [Polynomial.natDegree_neg]), Polynomial.natDegree_neg, hqdeg]
        rw [hpdeg, hqdeg] at hlt; omega
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rwa [Polynomial.natDegree_neg]), hpdeg]
        rw [hpdeg, hqdeg] at hgt; omega
    omega
  have hp_deg : p.natDegree = 0 := by
    have : (p ^ 2).natDegree = 0 := by simpa [nu, hq0] using hnu_deg
    rw [Polynomial.natDegree_pow] at this
    omega
  refine ⟨p.coeff 0, ?_, ?_⟩
  · intro hc0
    have hp0 : p = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg, hc0, map_zero]
    exact u.ne_zero (by
      have hu0 := hrepr (u : E0)
      change (u : E0) = algebraMap ℂ[X] E0 p + algebraMap ℂ[X] E0 q * yE0 at hu0
      simp [hu0, hp0, hq0])
  · rw [hrepr (u : E0)]
    change algebraMap ℂ[X] E0 p + algebraMap ℂ[X] E0 q * yE0 = _
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp_deg
    rw [hq0, map_zero, zero_mul, add_zero, hpC, Polynomial.coeff_C_zero]
    rfl

private noncomputable def evalE0 {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) : E0 →+* ℂ :=
  (coordEvalAlgHom a b hab).toRingHom

private lemma evalE0_x {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) : evalE0 hab xE0 = a := by
  simp [evalE0, coordEvalAlgHom, xE0]

private lemma evalE0_y {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) : evalE0 hab yE0 = b := by
  simp [evalE0, coordEvalAlgHom, yE0]

private lemma evalE0_C {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) (c : ℂ) :
    evalE0 hab (algebraMap ℂ E0 c) = c :=
  (coordEvalAlgHom a b hab).commutes c

private noncomputable def ptIdeal {a b : ℂ} (_ : b ^ 2 = a ^ 3 + a) : Ideal E0 :=
  WeierstrassCurve.Affine.CoordinateRing.XYIdeal (wCurve ℂ) a (Polynomial.C b)

private lemma ptIdeal_eq_span {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) :
    ptIdeal hab = Ideal.span {xE0 - algebraMap ℂ E0 a, yE0 - algebraMap ℂ E0 b} := by
  simp only [ptIdeal, WeierstrassCurve.Affine.CoordinateRing.XYIdeal,
    WeierstrassCurve.Affine.CoordinateRing.XClass,
    WeierstrassCurve.Affine.CoordinateRing.YClass, xE0, yE0]
  have h1 : AdjoinRoot.mk (wCurve ℂ).polynomial (Polynomial.C (Polynomial.X - Polynomial.C a)) =
      algebraMap ℂ[X] E0 Polynomial.X - algebraMap ℂ E0 a := by
    rw [map_sub]
    rfl
  have h2 : AdjoinRoot.mk (wCurve ℂ).polynomial (Polynomial.X - Polynomial.C (Polynomial.C b)) =
      AdjoinRoot.root (wCurve ℂ).polynomial - algebraMap ℂ E0 b := by
    rw [map_sub]
    rfl
  rw [h1, h2]

private lemma mem_ptIdeal_of_eval {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) {z : E0}
    (hz : evalE0 hab z = 0) : z ∈ ptIdeal hab := by
  have heq : (Polynomial.eval (Polynomial.C b) (wCurve ℂ).polynomial).eval a = 0 := by
    have hns := wCurve_nonsingular_of_eq hab
    simpa [WeierstrassCurve.Affine.Equation] using hns.1
  let eqv := WeierstrassCurve.Affine.CoordinateRing.quotientXYIdealEquiv (W' := wCurve ℂ) heq
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply eqv.injective
  refine Eq.trans ?_ eqv.map_zero.symm
  have hsame : (eqv.toAlgHom.toRingHom.comp (Ideal.Quotient.mk (ptIdeal hab))) = evalE0 hab := by
    refine RingHom.ext fun w => AdjoinRoot.induction_on (wCurve ℂ).polynomial w fun P => ?_
    let g1 := eqv.toAlgHom.toRingHom.comp (Ideal.Quotient.mk (ptIdeal hab))
    have hof : g1.comp (AdjoinRoot.of (wCurve ℂ).polynomial) =
        (evalE0 hab).comp (AdjoinRoot.of (wCurve ℂ).polynomial) := by
      apply Polynomial.ringHom_ext'
      · ext c
        change eqv (Ideal.Quotient.mk _ (algebraMap ℂ E0 c)) = evalE0 hab (algebraMap ℂ E0 c)
        rw [evalE0_C]
        exact eqv.commutes c
      · change eqv (Ideal.Quotient.mk _ xE0) = evalE0 hab xE0
        rw [evalE0_x]
        have hxmem : xE0 - algebraMap ℂ E0 a ∈ ptIdeal hab := by
          rw [ptIdeal_eq_span]
          exact Ideal.subset_span (Set.mem_insert _ _)
        have hxq : Ideal.Quotient.mk (ptIdeal hab) xE0 =
            Ideal.Quotient.mk (ptIdeal hab) (algebraMap ℂ E0 a) :=
          Ideal.Quotient.eq.mpr hxmem
        exact (congr_arg eqv hxq).trans (eqv.commutes a)
    have hrt : g1 yE0 = evalE0 hab yE0 := by
      change eqv (Ideal.Quotient.mk _ yE0) = evalE0 hab yE0
      rw [evalE0_y]
      have hymem : yE0 - algebraMap ℂ E0 b ∈ ptIdeal hab := by
        rw [ptIdeal_eq_span]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hyq : Ideal.Quotient.mk (ptIdeal hab) yE0 =
          Ideal.Quotient.mk (ptIdeal hab) (algebraMap ℂ E0 b) :=
        Ideal.Quotient.eq.mpr hymem
      exact (congr_arg eqv hyq).trans (eqv.commutes b)
    change g1 (AdjoinRoot.mk (wCurve ℂ).polynomial P) =
      evalE0 hab (AdjoinRoot.mk (wCurve ℂ).polynomial P)
    refine Polynomial.induction_on' P
      (fun P₁ P₂ h₁ h₂ => by simp only [map_add, h₁, h₂]) fun m q => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      map_mul, map_pow, map_mul, map_pow]
    rw [show g1 (AdjoinRoot.of (wCurve ℂ).polynomial q) =
        evalE0 hab (AdjoinRoot.of (wCurve ℂ).polynomial q) from RingHom.congr_fun hof q,
      show g1 (AdjoinRoot.root (wCurve ℂ).polynomial) =
        evalE0 hab (AdjoinRoot.root (wCurve ℂ).polynomial) from hrt]
  exact RingHom.congr_fun hsame z ▸ hz

private lemma ptIdeal_isMaximal {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) :
    (ptIdeal hab).IsMaximal := by
  have heq : (Polynomial.eval (Polynomial.C b) (wCurve ℂ).polynomial).eval a = 0 := by
    simpa [WeierstrassCurve.Affine.Equation] using (wCurve_nonsingular_of_eq hab).1
  let eqv := WeierstrassCurve.Affine.CoordinateRing.quotientXYIdealEquiv (W' := wCurve ℂ) heq
  exact Ideal.Quotient.maximal_of_isField _ (eqv.toMulEquiv.isField (Field.toIsField ℂ))

private lemma ptIdeal_ne_bot {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) : ptIdeal hab ≠ ⊥ := by
  intro hbot
  have hxmem : xE0 - algebraMap ℂ E0 a ∈ ptIdeal hab := by
    rw [ptIdeal_eq_span]
    exact Ideal.subset_span (Set.mem_insert _ _)
  rw [hbot, Ideal.mem_bot] at hxmem
  apply WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero (W' := wCurve ℂ) a
  change AdjoinRoot.mk (wCurve ℂ).polynomial (Polynomial.C (Polynomial.X - Polynomial.C a)) = 0
  rw [map_sub]
  exact hxmem

private lemma ptIdeal_prime {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) : Prime (ptIdeal hab) :=
  (Ideal.prime_iff_isPrime (ptIdeal_ne_bot hab)).mpr (ptIdeal_isMaximal hab).isPrime

private lemma ptIdeal_inj {a₁ b₁ a₂ b₂ : ℂ} (h₁ : b₁ ^ 2 = a₁ ^ 3 + a₁)
    (h₂ : b₂ ^ 2 = a₂ ^ 3 + a₂) (heq : ptIdeal h₁ = ptIdeal h₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hvan : ∀ z ∈ ptIdeal h₂, evalE0 h₂ z = 0 := by
    rw [ptIdeal_eq_span h₂]
    intro z hz
    refine Submodule.span_induction ?_ (map_zero _)
      (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
      (fun c u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
    rintro _ (rfl | rfl)
    · rw [map_sub, evalE0_x, evalE0_C, sub_self]
    · rw [map_sub, evalE0_y, evalE0_C, sub_self]
  have hx : xE0 - algebraMap ℂ E0 a₁ ∈ ptIdeal h₂ := by
    rw [← heq, ptIdeal_eq_span]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hy : yE0 - algebraMap ℂ E0 b₁ ∈ ptIdeal h₂ := by
    rw [← heq, ptIdeal_eq_span]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hax := hvan _ hx
  have hby := hvan _ hy
  rw [map_sub, evalE0_x, evalE0_C, sub_eq_zero] at hax
  rw [map_sub, evalE0_y, evalE0_C, sub_eq_zero] at hby
  exact ⟨hax.symm, hby.symm⟩

private lemma ptIdeal_map_sigma0 {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) :
    (ptIdeal hab).map sigma0.toRingHom =
      ptIdeal (a := conjC a) (b := conjC b)
        (by simpa [map_pow, map_add] using congr_arg conjC hab) := by
  rw [ptIdeal_eq_span, ptIdeal_eq_span, Ideal.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl | rfl, rfl⟩
    · left
      change (sigma0 (xE0 - algebraMap ℂ E0 a)) = _
      rw [map_sub, sigma0_xE0, sigma0_algC]
    · right
      change (sigma0 (yE0 - algebraMap ℂ E0 b)) = _
      rw [map_sub, sigma0_yE0, sigma0_algC]
  · rintro (rfl | rfl)
    · exact ⟨xE0 - algebraMap ℂ E0 a, Or.inl rfl, by
        change sigma0 (xE0 - algebraMap ℂ E0 a) = _
        rw [map_sub, sigma0_xE0, sigma0_algC]⟩
    · exact ⟨yE0 - algebraMap ℂ E0 b, Or.inr rfl, by
        change sigma0 (yE0 - algebraMap ℂ E0 b) = _
        rw [map_sub, sigma0_yE0, sigma0_algC]⟩

private lemma ptIdeal_mul_neg {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) :
    ptIdeal hab * ptIdeal (a := a) (b := -b) (by rw [neg_sq, hab]) =
      Ideal.span {xE0 - algebraMap ℂ E0 a} := by
  have h := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_neg_mul
    (wCurve_nonsingular_of_eq hab)
  rw [mul_comm] at h
  simp only [ptIdeal, wCurve_negY] at h ⊢
  refine h.trans ?_
  simp only [WeierstrassCurve.Affine.CoordinateRing.XIdeal,
    WeierstrassCurve.Affine.CoordinateRing.XClass, xE0, map_sub]
  rfl

private lemma ptIdeal_mk0_eq_toClass [DecidableEq ℂ] {a b : ℂ} (hab : b ^ 2 = a ^ 3 + a) :
    Additive.ofMul (ClassGroup.mk0 ⟨ptIdeal hab,
      mem_nonZeroDivisors_iff_ne_zero.mpr (ptIdeal_ne_bot hab)⟩) =
      WeierstrassCurve.Affine.Point.toClass
        (WeierstrassCurve.Affine.Point.some _ _ (wCurve_nonsingular_of_eq hab)) := by
  rw [WeierstrassCurve.Affine.Point.toClass_some]
  change ClassGroup.mk0 _ = ClassGroup.mk (wCurve ℂ).FunctionField _
  rw [← ClassGroup.mk_mk0 (wCurve ℂ).FunctionField]
  congr 1
  ext z
  simp [WeierstrassCurve.Affine.CoordinateRing.XYIdeal'_eq, ptIdeal]

private noncomputable def prP (k : ℕ) : Ideal E0 := ptIdeal (bSeq_sq k)
private noncomputable def prPm (k : ℕ) : Ideal E0 :=
  ptIdeal (a := aSeq k) (b := -bSeq k) (by rw [neg_sq, bSeq_sq k])
private noncomputable def prPb (k : ℕ) : Ideal E0 := ptIdeal (conj_bSeq_sq k)
private noncomputable def prPbm (k : ℕ) : Ideal E0 :=
  ptIdeal (a := conjC (aSeq k)) (b := -conjC (bSeq k)) (by rw [neg_sq, conj_bSeq_sq k])
private noncomputable def prT : Ideal E0 :=
  ptIdeal (a := (0 : ℂ)) (b := (0 : ℂ)) (by norm_num)

private noncomputable def prSlot (k : ℕ) : Fin 4 → Ideal E0
  | 0 => prP k
  | 1 => prPm k
  | 2 => prPb k
  | 3 => prPbm k

private lemma prSlot_prime (k : ℕ) (s : Fin 4) : Prime (prSlot k s) := by
  fin_cases s
  · exact ptIdeal_prime (bSeq_sq k)
  · exact ptIdeal_prime (by rw [neg_sq, bSeq_sq k])
  · exact ptIdeal_prime (conj_bSeq_sq k)
  · exact ptIdeal_prime (by rw [neg_sq, conj_bSeq_sq k])

private lemma prSlot_ne_bot (k : ℕ) (s : Fin 4) : prSlot k s ≠ ⊥ :=
  (prSlot_prime k s).ne_zero

private lemma prT_prime : Prime prT := ptIdeal_prime _
private lemma prT_ne_bot : prT ≠ ⊥ := prT_prime.ne_zero

private lemma prSlot_coords (k : ℕ) (s : Fin 4) :
    let ab : ℂ × ℂ := match s with
      | 0 => (aSeq k, bSeq k)
      | 1 => (aSeq k, -bSeq k)
      | 2 => (conjC (aSeq k), conjC (bSeq k))
      | 3 => (conjC (aSeq k), -conjC (bSeq k))
    ∃ h : ab.2 ^ 2 = ab.1 ^ 3 + ab.1, prSlot k s = ptIdeal h := by
  fin_cases s
  · exact ⟨bSeq_sq k, rfl⟩
  · exact ⟨by rw [neg_sq, bSeq_sq k], rfl⟩
  · exact ⟨conj_bSeq_sq k, rfl⟩
  · exact ⟨by rw [neg_sq, conj_bSeq_sq k], rfl⟩

private lemma prSlot_injective : Function.Injective (fun p : ℕ × Fin 4 => prSlot p.1 p.2) := by
  rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ heq
  rcases prSlot_coords k₁ s₁ with ⟨h₁, he₁⟩
  rcases prSlot_coords k₂ s₂ with ⟨h₂, he₂⟩
  have hinj := ptIdeal_inj h₁ h₂ (he₁.symm.trans (heq.trans he₂))
  have hk : k₁ = k₂ := by
    by_contra hne
    have hdisj := aSeq_disjoint hne
    fin_cases s₁ <;> fin_cases s₂ <;> simp_all
  subst hk
  have hb1 : bSeq k₁ ≠ -bSeq k₁ := fun h => bSeq_ne_zero k₁ (by linear_combination h / 2)
  have hb2 : conjC (bSeq k₁) ≠ -conjC (bSeq k₁) :=
    fun h => conj_bSeq_ne_zero k₁ (by linear_combination h / 2)
  have ha : aSeq k₁ ≠ conjC (aSeq k₁) := aSeq_ne_conj k₁
  fin_cases s₁ <;> fin_cases s₂ <;> simp_all

private lemma prSlot_ne_prT (k : ℕ) (s : Fin 4) : prSlot k s ≠ prT := by
  intro heq
  rcases prSlot_coords k s with ⟨h₁, he₁⟩
  have hinj := ptIdeal_inj h₁ (by norm_num) (he₁.symm.trans heq)
  have ha0 := aSeq_ne_zero k
  have hca0 := conj_aSeq_ne_zero k
  fin_cases s <;> simp_all

private def conjSlot : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1

private lemma prSlot_map_sigma0 (k : ℕ) (s : Fin 4) :
    (prSlot k s).map sigma0.toRingHom = prSlot k (conjSlot s) := by
  fin_cases s
  · exact ptIdeal_map_sigma0 (bSeq_sq k)
  · simp only [prSlot, prPm, prPbm, conjSlot, ptIdeal_map_sigma0, map_neg]
  · simp only [prSlot, prPb, prP, conjSlot, ptIdeal_map_sigma0]
    congr 1 <;> exact Complex.conj_conj _
  · simp only [prSlot, prPbm, prPm, conjSlot, ptIdeal_map_sigma0, map_neg]
    congr 1
    · exact Complex.conj_conj _
    · rw [Complex.conj_conj]

private noncomputable def pPoly (k : ℕ) : ℝ[X] :=
  Polynomial.X ^ 2 + Polynomial.C (tSeq k ^ 2) * Polynomial.X + 1

private noncomputable def pElem (k : ℕ) : D0 :=
  algebraMap ℝ[X] D0 (pPoly k)

private lemma pElem_ne_zero (k : ℕ) : pElem k ≠ 0 := by
  intro h
  have hp0 : pPoly k = 0 := FaithfulSMul.algebraMap_injective ℝ[X] D0 (by rw [map_zero]; exact h)
  have := congr_arg (fun q : ℝ[X] => q.coeff 0) hp0
  simp [pPoly] at this

private lemma iota0_pElem (k : ℕ) :
    iota0 (pElem k) = xE0 ^ 2 + algebraMap ℂ E0 (((tSeq k : ℝ) : ℂ) ^ 2) * xE0 + 1 := by
  dsimp [pElem, pPoly]
  simp only [map_add, map_pow, map_mul, map_one]
  have hx : iota0 (AdjoinRoot.of (wCurve ℝ).polynomial Polynomial.X) = xE0 := iota0_xD0
  have hc : iota0 (AdjoinRoot.of (wCurve ℝ).polynomial (Polynomial.C (tSeq k))) =
      algebraMap ℂ E0 ((tSeq k : ℝ) : ℂ) := iota0_ofReal (tSeq k)
  rw [hx, hc]

private lemma iota0_pElem_factor (k : ℕ) :
    iota0 (pElem k) =
      (xE0 - algebraMap ℂ E0 (aSeq k)) * (xE0 - algebraMap ℂ E0 (conjC (aSeq k))) := by
  rw [iota0_pElem]
  calc
    xE0 ^ 2 + algebraMap ℂ E0 (((tSeq k : ℝ) : ℂ) ^ 2) * xE0 + 1
        = xE0 ^ 2 - algebraMap ℂ E0 (aSeq k + conjC (aSeq k)) * xE0 +
          algebraMap ℂ E0 (aSeq k * conjC (aSeq k)) := by
        rw [aSeq_add_conj, aSeq_mul_conj, map_neg, map_one]
        ring
    _ = _ := by
        rw [map_add, map_mul]
        ring

private lemma span_x_sub_a (k : ℕ) :
    Ideal.span ({xE0 - algebraMap ℂ E0 (aSeq k)} : Set E0) = prP k * prPm k :=
  (ptIdeal_mul_neg (bSeq_sq k)).symm

private lemma span_x_sub_ca (k : ℕ) :
    Ideal.span ({xE0 - algebraMap ℂ E0 (conjC (aSeq k))} : Set E0) = prPb k * prPbm k :=
  (ptIdeal_mul_neg (conj_bSeq_sq k)).symm

private lemma span_xE0 : Ideal.span ({xE0} : Set E0) = prT * prT := by
  have h := (ptIdeal_mul_neg (a := (0 : ℂ)) (b := (0 : ℂ)) (by norm_num)).symm
  simpa [prT] using h

private lemma span_iota0_pElem (k : ℕ) :
    Ideal.span ({iota0 (pElem k)} : Set E0) = prP k * prPm k * prPb k * prPbm k := by
  rw [iota0_pElem_factor, ← Ideal.span_singleton_mul_span_singleton,
    span_x_sub_a, span_x_sub_ca, ← mul_assoc]

private noncomputable def ellElem (k : ℕ) : E0 :=
  yE0 - algebraMap ℂ E0 (Complex.I * ((tSeq k : ℝ) : ℂ)) * xE0

private lemma ellElem_ne_zero (k : ℕ) : ellElem k ≠ 0 := by
  intro h
  let B := WeierstrassCurve.Affine.CoordinateRing.basis (wCurve ℂ)
  have heq : ∑ i : Fin 2,
      (![-Polynomial.C (Complex.I * ((tSeq k : ℝ) : ℂ)) * Polynomial.X, 1] i) • B i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [WeierstrassCurve.Affine.CoordinateRing.basis_apply, B, Matrix.cons_val_zero,
      Matrix.cons_val_one, Algebra.smul_def, map_mul, map_neg, map_one, one_mul,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
    change -(algebraMap ℂ E0 Complex.I * algebraMap ℂ E0 ((tSeq k : ℝ) : ℂ)) * xE0 + yE0 = 0
    rw [← map_mul]
    dsimp only [ellElem] at h
    linear_combination h
  have h1 := Fintype.linearIndependent_iff.mp B.linearIndependent _ heq 1
  exact one_ne_zero h1

private lemma sigma0_ellElem (k : ℕ) :
    sigma0 (ellElem k) = yE0 + algebraMap ℂ E0 (Complex.I * ((tSeq k : ℝ) : ℂ)) * xE0 := by
  simp only [ellElem, map_sub, map_mul, sigma0_yE0, sigma0_xE0, sigma0_algC,
    Complex.conj_I, Complex.conj_ofReal, neg_mul, map_neg, sub_neg_eq_add]

private lemma ellElem_mul_sigma0 (k : ℕ) :
    ellElem k * sigma0 (ellElem k) = xE0 * iota0 (pElem k) := by
  rw [sigma0_ellElem, ellElem, iota0_pElem]
  calc
    (yE0 - algebraMap ℂ E0 (Complex.I * ((tSeq k : ℝ) : ℂ)) * xE0) *
        (yE0 + algebraMap ℂ E0 (Complex.I * ((tSeq k : ℝ) : ℂ)) * xE0)
        = yE0 ^ 2 - algebraMap ℂ E0 ((Complex.I * ((tSeq k : ℝ) : ℂ)) ^ 2) * xE0 ^ 2 := by
        rw [map_pow]
        ring
    _ = xE0 ^ 3 + xE0 + algebraMap ℂ E0 (((tSeq k : ℝ) : ℂ) ^ 2) * xE0 ^ 2 := by
        rw [yE0_sq, mul_pow, Complex.I_sq, neg_one_mul, map_neg, neg_mul, sub_neg_eq_add]
    _ = _ := by ring

private lemma span_ellElem (k : ℕ) :
    Ideal.span ({ellElem k} : Set E0) = prT * prP k * prPbm k := by
  have hle1 : Ideal.span ({ellElem k} : Set E0) ≤ prT * prP k * prPbm k := by
    have hT : ellElem k ∈ prT := mem_ptIdeal_of_eval _ (by
      simp [ellElem, evalE0_y, evalE0_x, evalE0_C])
    have hP : ellElem k ∈ prP k := mem_ptIdeal_of_eval _ (by
      simp [ellElem, evalE0_y, evalE0_x, evalE0_C, bSeq])
    have hPbm : ellElem k ∈ prPbm k := mem_ptIdeal_of_eval _ (by
      simp [ellElem, evalE0_y, evalE0_x, evalE0_C, conj_bSeq])
    have _ : prT.IsMaximal := ptIdeal_isMaximal _
    have _ : (prP k).IsMaximal := ptIdeal_isMaximal _
    have _ : (prPbm k).IsMaximal := ptIdeal_isMaximal _
    have hcop1 : IsCoprime prT (prP k) := Ideal.isCoprime_of_isMaximal (prSlot_ne_prT k 0).symm
    have hcop2 : IsCoprime (prT * prP k) (prPbm k) :=
      IsCoprime.mul_left (Ideal.isCoprime_of_isMaximal (prSlot_ne_prT k 3).symm)
        (Ideal.isCoprime_of_isMaximal fun h => by
          have := @prSlot_injective (k, 0) (k, 3) h; simp at this)
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mul_eq_inf_of_isCoprime hcop2,
      Ideal.mul_eq_inf_of_isCoprime hcop1]
    exact ⟨⟨hT, hP⟩, hPbm⟩
  have hle2 : Ideal.span ({sigma0 (ellElem k)} : Set E0) ≤ prT * prPb k * prPm k := by
    have h := Ideal.map_mono (f := sigma0.toRingHom) hle1
    have hTσ : prT.map sigma0.toRingHom = prT := by
      simpa [prT] using ptIdeal_map_sigma0 (a := (0 : ℂ)) (b := (0 : ℂ)) (by norm_num)
    have h0 := prSlot_map_sigma0 k 0
    have h3 := prSlot_map_sigma0 k 3
    dsimp [prSlot, conjSlot] at h0 h3
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul, Ideal.map_mul] at h
    exact hTσ ▸ h0 ▸ h3 ▸ h
  have hprod : Ideal.span ({ellElem k} : Set E0) * Ideal.span ({sigma0 (ellElem k)} : Set E0) =
      (prT * prP k * prPbm k) * (prT * prPb k * prPm k) := by
    rw [Ideal.span_singleton_mul_span_singleton, ellElem_mul_sigma0,
      ← Ideal.span_singleton_mul_span_singleton, span_xE0, span_iota0_pElem]
    ring
  rcases Ideal.dvd_iff_le.mpr hle1 with ⟨C₁, hC₁⟩
  rcases Ideal.dvd_iff_le.mpr hle2 with ⟨C₂, hC₂⟩
  have hR1 : prT * prP k * prPbm k ≠ ⊥ :=
    mul_ne_zero (mul_ne_zero prT_ne_bot (prSlot_ne_bot k 0)) (prSlot_ne_bot k 3)
  have hR2 : prT * prPb k * prPm k ≠ ⊥ :=
    mul_ne_zero (mul_ne_zero prT_ne_bot (prSlot_ne_bot k 2)) (prSlot_ne_bot k 1)
  have hC12 : C₁ * C₂ = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero hR1 hR2)
    calc
      prT * prP k * prPbm k * (prT * prPb k * prPm k) * (C₁ * C₂)
          = (prT * prP k * prPbm k * C₁) * (prT * prPb k * prPm k * C₂) := by ring
      _ = prT * prP k * prPbm k * (prT * prPb k * prPm k) * 1 := by
          rw [← hC₁, ← hC₂, hprod, mul_one]
  have hC1_top : C₁ = 1 := by
    have hle : (⊤ : Ideal E0) ≤ C₁ := by
      rw [← Ideal.one_eq_top, ← hC12]
      exact Ideal.mul_le_left
    rw [Ideal.one_eq_top]
    exact top_unique hle
  rw [hC₁, hC1_top, mul_one]

private noncomputable def nfCount (P I : Ideal E0) : ℕ :=
  @Multiset.count _ (Classical.decEq _) P (UniqueFactorizationMonoid.normalizedFactors I)

private lemma nfCount_mul (P : Ideal E0) {I J : Ideal E0} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    nfCount P (I * J) = nfCount P I + nfCount P J := by
  let _ : DecidableEq (Ideal E0) := Classical.decEq _
  change Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (I * J)) = _
  exact (congr_arg (Multiset.count P)
    (UniqueFactorizationMonoid.normalizedFactors_mul hI hJ)).trans (Multiset.count_add P _ _)

private lemma nfCount_pow (P : Ideal E0) {I : Ideal E0} (n : ℕ) :
    nfCount P (I ^ n) = n * nfCount P I := by
  let _ : DecidableEq (Ideal E0) := Classical.decEq _
  change Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (I ^ n)) = _
  rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
  dsimp only [nfCount]

private lemma nfCount_prime_eq {P Q : Ideal E0} (hP : Prime P) (hQ : Prime Q) :
    nfCount P Q = if P = Q then 1 else 0 := by
  let _ : DecidableEq (Ideal E0) := Classical.decEq _
  have hnorm : normalize Q = Q := normalize_eq Q
  change Multiset.count P (UniqueFactorizationMonoid.normalizedFactors Q) = _
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hQ.irreducible, hnorm,
    Multiset.count_singleton]
  have _ := hP
  by_cases h : P = Q
  · subst h; simp
  · simp [h]

private lemma nfCount_one (P : Ideal E0) : nfCount P 1 = 0 := by
  let _ : DecidableEq (Ideal E0) := Classical.decEq _
  exact (congr_arg (Multiset.count P)
    (UniqueFactorizationMonoid.normalizedFactors_one (α := Ideal E0))).trans
    (Multiset.count_zero P)

private lemma nfCount_finset_prod (P : Ideal E0) {ι : Type*} (S : Finset ι) (f : ι → Ideal E0)
    (hf : ∀ i ∈ S, f i ≠ ⊥) :
    nfCount P (∏ i ∈ S, f i) = ∑ i ∈ S, nfCount P (f i) := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, nfCount_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      nfCount_mul P (hf a (Finset.mem_insert_self a S))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma nfCount_sigma0 (k : ℕ) (s : Fin 4) {g : E0} (hg : g ≠ 0) :
    nfCount (prSlot k s) (Ideal.span {sigma0 g}) =
      nfCount (prSlot k (conjSlot s)) (Ideal.span {g}) := by
  let _ : DecidableEq (Ideal E0) := Classical.decEq _
  have hI : Ideal.span ({g} : Set E0) ≠ ⊥ := span_ne_bot hg
  have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hI
  have heqI : Ideal.span ({g} : Set E0) =
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({g} : Set E0))).prod :=
    associated_iff_eq.mp hprod.symm
  have hmap : Ideal.span ({sigma0 g} : Set E0) =
      ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({g} : Set E0))).map
        (Ideal.map sigma0.toRingHom)).prod := by
    have h := congr_arg (Ideal.map sigma0.toRingHom) heqI
    have hspan : (Ideal.span ({g} : Set E0)).map sigma0.toRingHom =
        Ideal.span ({sigma0 g} : Set E0) := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [hspan] at h
    refine h.trans ?_
    generalize UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({g} : Set E0)) = M
    induction M using Multiset.induction_on with
    | empty =>
      rw [Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, Ideal.one_eq_top,
        Ideal.map_top]
    | cons a M ih =>
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Ideal.map_mul, ih]
  have hprimes : ∀ Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span ({g} : Set E0))).map (Ideal.map sigma0.toRingHom),
      Prime Q := by
    intro Q hQ
    rcases Multiset.mem_map.mp hQ with ⟨P, hP, rfl⟩
    have hPp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hmap_equiv : P.map sigma0.toRingHom = P.comap sigma0.symm.toRingHom := by
      ext z
      simp only [Ideal.mem_comap]
      constructor
      · intro hz
        refine Submodule.span_induction ?_ (by simp)
          (fun u v _ _ hu hv => by simpa [map_add] using P.add_mem hu hv)
          (fun c u _ hu => by simpa [map_mul] using P.mul_mem_left _ hu) hz
        rintro _ ⟨w, hw, rfl⟩
        simpa using hw
      · intro hz
        have hm := Ideal.mem_map_of_mem sigma0.toRingHom hz
        simpa using hm
    have hne : P.map sigma0.toRingHom ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective sigma0.injective).not.mpr hPp.ne_zero
    have _ : P.IsPrime := (Ideal.prime_iff_isPrime hPp.ne_zero).mp hPp
    rw [Ideal.prime_iff_isPrime hne, hmap_equiv]
    exact Ideal.IsPrime.comap sigma0.symm.toRingHom
  have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({sigma0 g} : Set E0)) =
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({g} : Set E0))).map
        (Ideal.map sigma0.toRingHom) := by
    rw [hmap]
    exact UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hprimes
  change Multiset.count (prSlot k s)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({sigma0 g} : Set E0))) = _
  rw [hnf_eq]
  have hbij : Ideal.map sigma0.toRingHom (prSlot k (conjSlot s)) = prSlot k s := by
    rw [prSlot_map_sigma0]
    fin_cases s <;> rfl
  rw [← hbij, Multiset.count_map_eq_count' _ _
    (fun I J hIJ => by
      have h1 := congr_arg (Ideal.map sigma0.symm.toRingHom) hIJ
      simpa [Ideal.map_map] using h1)]
  dsimp only [nfCount]

private lemma ideal_eq_prod_prSlot {I : Ideal E0} (hI : I ≠ ⊥) (K : Finset ℕ)
    (hsupp : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
      ∃ k ∈ K, ∃ s : Fin 4, P = prSlot k s) :
    I = ∏ k ∈ K, ∏ s : Fin 4, (prSlot k s) ^ nfCount (prSlot k s) I := by
  let _ : DecidableEq (Ideal E0) := Classical.decEq _
  have hprod : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)
  let allP : Finset (Ideal E0) :=
    K.biUnion fun k => Finset.univ.image fun s : Fin 4 => prSlot k s
  have htoF : (UniqueFactorizationMonoid.normalizedFactors I).toFinset ⊆ allP := by
    intro P hP
    rcases hsupp P (Multiset.mem_toFinset.mp hP) with ⟨k, hk, s, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
  calc
    I = (UniqueFactorizationMonoid.normalizedFactors I).prod := hprod.symm
    _ = ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
          P ^ nfCount P I := Finset.prod_multiset_count _
    _ = ∏ P ∈ allP, P ^ nfCount P I := by
        refine Finset.prod_subset htoF fun P _ hnot => ?_
        have h0 : nfCount P I = 0 :=
          Multiset.count_eq_zero.mpr (fun hm => hnot (Multiset.mem_toFinset.mpr hm))
        rw [h0, pow_zero]
    _ = ∏ k ∈ K, ∏ s : Fin 4, (prSlot k s) ^ nfCount (prSlot k s) I := by
        rw [Finset.prod_biUnion]
        · refine Finset.prod_congr rfl fun k _ => ?_
          rw [Finset.prod_image]
          intro s₁ _ s₂ _ h
          exact (Prod.mk.inj (@prSlot_injective (k, s₁) (k, s₂) h)).2
        · intro k₁ _ k₂ _ hne S hS₁ hS₂ P hP
          rcases Finset.mem_image.mp (hS₁ hP) with ⟨s₁, _, rfl⟩
          rcases Finset.mem_image.mp (hS₂ hP) with ⟨s₂, _, heq⟩
          exact False.elim (hne (Prod.mk.inj (@prSlot_injective (k₁, s₁) (k₂, s₂) heq.symm)).1)

private lemma principal_prSlot_relation {g : E0} (hg : g ≠ 0) (K : Finset ℕ)
    (hsupp : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({g} : Set E0)),
      ∃ k ∈ K, ∃ s : Fin 4, P = prSlot k s) :
    let I := Ideal.span ({g} : Set E0)
    (∀ k ∈ K, (nfCount (prP k) I : ℤ) - nfCount (prPm k) I +
      nfCount (prPb k) I - nfCount (prPbm k) I = 0) ∧
    Even (∑ k ∈ K, ((nfCount (prPb k) I : ℤ) + nfCount (prPbm k) I)) := by
  let _ : DecidableEq ℂ := Classical.decEq ℂ
  let I := Ideal.span ({g} : Set E0)
  have hI0 : I ≠ ⊥ := span_ne_bot hg
  have hfac := ideal_eq_prod_prSlot hI0 K hsupp
  let mkI : ∀ {J : Ideal E0}, J ≠ ⊥ → Additive (ClassGroup E0) :=
    fun {J} hJ => Additive.ofMul (ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩)
  have hmk_mul : ∀ {J₁ J₂ : Ideal E0} (h₁ : J₁ ≠ ⊥) (h₂ : J₂ ≠ ⊥),
      mkI (mul_ne_zero h₁ h₂) = mkI h₁ + mkI h₂ := fun {J₁ J₂} h₁ h₂ => by
    change Additive.ofMul (ClassGroup.mk0
      (⟨J₁, mem_nonZeroDivisors_iff_ne_zero.mpr h₁⟩ *
        ⟨J₂, mem_nonZeroDivisors_iff_ne_zero.mpr h₂⟩)) = _
    rw [map_mul, ofMul_mul]
  have hmk_pow : ∀ {J : Ideal E0} (hJ : J ≠ ⊥) (m : ℕ),
      mkI (pow_ne_zero m hJ) = m • mkI hJ := by
    intro J hJ m
    induction m with
    | zero =>
      simp only [zero_smul]
      change Additive.ofMul (ClassGroup.mk0 1) = 0
      rw [map_one, ofMul_one]
    | succ m ih =>
      simp_rw [pow_succ]
      rw [hmk_mul (pow_ne_zero m hJ) hJ, ih, succ_nsmul]
  have hmk_eq : ∀ {J₁ J₂ : Ideal E0} (h₁ : J₁ ≠ ⊥) (h₂ : J₂ ≠ ⊥),
      J₁ = J₂ → mkI h₁ = mkI h₂ := fun _ _ h => by subst h; rfl
  have hmk_prod_nat : ∀ (S : Finset ℕ) (f : ℕ → Ideal E0) (g : ℕ → Additive (ClassGroup E0)),
      (∀ k ∈ S, ∃ hk : f k ≠ ⊥, mkI hk = g k) →
      ∃ hS : (∏ k ∈ S, f k) ≠ ⊥, mkI hS = ∑ k ∈ S, g k := by
    intro S f g hfg
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp, ?_⟩
      simp only [Finset.prod_empty, Finset.sum_empty]
      change Additive.ofMul (ClassGroup.mk0 1) = 0
      rw [map_one, ofMul_one]
    | insert a S ha ih =>
      rcases hfg a (Finset.mem_insert_self a S) with ⟨hfa, hga⟩
      rcases ih (fun k hk => hfg k (Finset.mem_insert_of_mem hk)) with ⟨hfS, hgS⟩
      refine ⟨by rw [Finset.prod_insert ha]; exact mul_ne_zero hfa hfS, ?_⟩
      rw [hmk_eq (by rw [Finset.prod_insert ha]; exact mul_ne_zero hfa hfS)
        (mul_ne_zero hfa hfS) (Finset.prod_insert ha), hmk_mul hfa hfS, hga, hgS,
        Finset.sum_insert ha]
  let slotPt : ℕ → Fin 4 → (wCurve ℂ).Point := fun k s =>
    match s with
    | 0 => qPt k
    | 1 => -qPt k
    | 2 => qBarPt k
    | 3 => -qBarPt k
  have hslot_cls : ∀ k s, mkI (prSlot_ne_bot k s) =
      WeierstrassCurve.Affine.Point.toClass (slotPt k s) := by
    intro k s
    fin_cases s
    · exact ptIdeal_mk0_eq_toClass (bSeq_sq k)
    · refine (ptIdeal_mk0_eq_toClass (show (-bSeq k) ^ 2 = aSeq k ^ 3 + aSeq k by
        rw [neg_sq]; exact bSeq_sq k)).trans ?_
      congr 1
      dsimp only [slotPt, qPt]
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨rfl, (wCurve_negY _ _).symm⟩
    · exact ptIdeal_mk0_eq_toClass (conj_bSeq_sq k)
    · refine (ptIdeal_mk0_eq_toClass (show (-conjC (bSeq k)) ^ 2 =
          conjC (aSeq k) ^ 3 + conjC (aSeq k) by
        rw [neg_sq]; exact conj_bSeq_sq k)).trans ?_
      congr 1
      dsimp only [slotPt, qBarPt]
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨rfl, (wCurve_negY _ _).symm⟩
  have h0_cls : mkI hI0 = 0 := by
    change Additive.ofMul (ClassGroup.mk0 _) = 0
    rw [← ofMul_one]
    congr 1
    exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨⟨g, rfl⟩⟩
  have hsum_cls : WeierstrassCurve.Affine.Point.toClass
      (∑ k ∈ K, ∑ s : Fin 4, nfCount (prSlot k s) I • slotPt k s) = 0 := by
    rcases hmk_prod_nat K (fun k => ∏ s : Fin 4, prSlot k s ^ nfCount (prSlot k s) I)
      (fun k => WeierstrassCurve.Affine.Point.toClass
        (∑ s : Fin 4, nfCount (prSlot k s) I • slotPt k s))
      (fun k _ => by
        have hp : ∀ s : Fin 4, prSlot k s ^ nfCount (prSlot k s) I ≠ ⊥ :=
          fun s => pow_ne_zero _ (prSlot_ne_bot k s)
        have h4 : (∏ s : Fin 4, prSlot k s ^ nfCount (prSlot k s) I) =
            ((prSlot k 0 ^ nfCount (prSlot k 0) I * prSlot k 1 ^ nfCount (prSlot k 1) I) *
              prSlot k 2 ^ nfCount (prSlot k 2) I) * prSlot k 3 ^ nfCount (prSlot k 3) I := by
          simp [Fin.prod_univ_four, mul_assoc]
        have hne4 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) (hp 2)) (hp 3)
        refine ⟨h4.symm ▸ hne4, ?_⟩
        rw [hmk_eq (h4.symm ▸ hne4) hne4 h4,
          hmk_mul (mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) (hp 2)) (hp 3),
          hmk_mul (mul_ne_zero (hp 0) (hp 1)) (hp 2),
          hmk_mul (hp 0) (hp 1),
          hmk_pow (prSlot_ne_bot k 0), hmk_pow (prSlot_ne_bot k 1),
          hmk_pow (prSlot_ne_bot k 2), hmk_pow (prSlot_ne_bot k 3),
          hslot_cls, hslot_cls, hslot_cls, hslot_cls,
          Fin.sum_univ_four, map_add, map_add, map_add,
          map_nsmul, map_nsmul, map_nsmul, map_nsmul]) with ⟨hKne, hKeq⟩
    rw [map_sum, ← hKeq, hmk_eq hKne hI0 hfac.symm, h0_cls]
  have hpt0 : (∑ k ∈ K, ∑ s : Fin 4, nfCount (prSlot k s) I • slotPt k s) = 0 :=
    WeierstrassCurve.Affine.Point.toClass_injective
      (hsum_cls.trans WeierstrassCurve.Affine.Point.toClass_zero.symm)
  let coef : ℕ → ℤ := fun k =>
    if k ∈ K then
      (nfCount (prP k) I : ℤ) - nfCount (prPm k) I +
        nfCount (prPb k) I - nfCount (prPbm k) I
    else 0
  let rt : ℤ := ∑ k ∈ K, ((nfCount (prPb k) I : ℤ) + nfCount (prPbm k) I)
  let M : ℕ := (K.sup id) + 1
  have hKsub : K ⊆ Finset.range M := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hrewrite : (∑ k ∈ Finset.range M, coef k • qPt k) + rt • tPt = 0 := by
    have hKeq : (∑ k ∈ Finset.range M, coef k • qPt k) =
        ∑ k ∈ K, ((nfCount (prP k) I : ℤ) - nfCount (prPm k) I +
          nfCount (prPb k) I - nfCount (prPbm k) I) • qPt k := by
      rw [← Finset.sum_subset hKsub (fun k _ hnot => by simp [coef, hnot])]
      exact Finset.sum_congr rfl fun k hk => by simp [coef, hk]
    rw [hKeq]
    have hrt_sum : rt • tPt =
        ∑ k ∈ K, ((nfCount (prPb k) I : ℤ) + nfCount (prPbm k) I) • tPt := by
      dsimp only [rt]
      exact Finset.induction_on K (by simp) fun a S ha ih => by
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_zsmul, ih]
    rw [hrt_sum, ← Finset.sum_add_distrib, ← hpt0]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.sum_univ_four, slotPt, prSlot, prP, prPm, prPb, prPbm,
      qBarPt_eq_qPt_add_tPt, neg_add_rev, neg_tPt, ← natCast_zsmul,
      add_zsmul, sub_zsmul, zsmul_add, zsmul_neg]
    abel
  rcases qPt_tPt_relation M coef rt hrewrite with ⟨hcoef, hrt⟩
  refine ⟨fun k hk => ?_, hrt⟩
  have := hcoef k (Finset.mem_range.mp (hKsub hk))
  simpa [coef, hk] using this

end CoordinateRings

/-! ### Section 5: Localized elliptic Dedekind domains `D_J` and exact capitulation kernel -/

section LocalizedFamily

private noncomputable def sMon (J : Set ℕ) : Submonoid D0 :=
  Submonoid.closure {d : D0 | ∃ k ∈ J, d = pElem k}

private lemma sMon_le_nzd (J : Set ℕ) : sMon J ≤ D0⁰ := by
  intro d hd
  refine Submonoid.closure_induction ?_ (Submonoid.one_mem _)
    (fun _ _ _ _ h₁ h₂ => Submonoid.mul_mem _ h₁ h₂) hd
  rintro _ ⟨k, _, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pElem_ne_zero k)

private noncomputable abbrev sMonE (J : Set ℕ) : Submonoid E0 :=
  (sMon J).map iota0

private lemma sMonE_le_nzd (J : Set ℕ) : sMonE J ≤ E0⁰ := by
  rintro _ ⟨d, hd, rfl⟩
  refine mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => ?_
  have hd0 : d = 0 := iota0_injective (by simpa using h0)
  exact mem_nonZeroDivisors_iff_ne_zero.mp (sMon_le_nzd J hd) hd0

private lemma sMon_factors (J : Set ℕ) {s : D0} (hs : s ∈ sMon J) :
    ∃ K : Finset ℕ, (↑K : Set ℕ) ⊆ J ∧
      (∀ P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({iota0 s} : Set E0)),
        ∃ k ∈ K, ∃ idx : Fin 4, P = prSlot k idx) ∧
      ∀ k : ℕ, ∀ idx : Fin 4,
        nfCount (prSlot k idx) (Ideal.span ({iota0 s} : Set E0)) =
          nfCount (prP k) (Ideal.span ({iota0 s} : Set E0)) := by
  refine Submonoid.closure_induction ?_ ?_ ?_ hs
  · rintro _ ⟨k, hk, rfl⟩
    refine ⟨{k}, by simpa using hk, ?_, ?_⟩
    · intro P hP
      rw [span_iota0_pElem] at hP
      have hmul : prP k * prPm k * prPb k * prPbm k =
          (Finset.univ.val.map fun idx : Fin 4 => prSlot k idx).prod := by
        change _ = ∏ idx : Fin 4, prSlot k idx
        simp [Fin.prod_univ_four, prSlot, mul_assoc]
      rw [hmul, UniqueFactorizationMonoid.normalizedFactors_prod_of_prime
        (fun Q hQ => by
          rcases Multiset.mem_map.mp hQ with ⟨idx, _, rfl⟩
          exact prSlot_prime k idx)] at hP
      rcases Multiset.mem_map.mp hP with ⟨idx, _, rfl⟩
      exact ⟨k, Finset.mem_singleton_self k, idx, rfl⟩
    · intro m idx
      have hcnt : ∀ j : Fin 4,
          nfCount (prSlot m j) (Ideal.span ({iota0 (pElem k)} : Set E0)) =
            if m = k then 1 else 0 := by
        intro j
        rw [span_iota0_pElem]
        change nfCount (prSlot m j) (prSlot k 0 * prSlot k 1 * prSlot k 2 * prSlot k 3) = _
        rw [nfCount_mul _ (mul_ne_zero (mul_ne_zero (prSlot_ne_bot k 0) (prSlot_ne_bot k 1))
            (prSlot_ne_bot k 2)) (prSlot_ne_bot k 3),
          nfCount_mul _ (mul_ne_zero (prSlot_ne_bot k 0) (prSlot_ne_bot k 1))
            (prSlot_ne_bot k 2),
          nfCount_mul _ (prSlot_ne_bot k 0) (prSlot_ne_bot k 1)]
        simp only [nfCount_prime_eq (prSlot_prime m j) (prSlot_prime k _)]
        have heq_iff : ∀ r : Fin 4, prSlot m j = prSlot k r ↔ m = k ∧ j = r := fun r =>
          ⟨fun h => Prod.mk.inj (@prSlot_injective (m, j) (k, r) h),
           fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
        simp only [heq_iff]
        fin_cases j <;> split_ifs <;> simp_all
      rw [hcnt idx, ← hcnt 0]
      rfl
  · refine ⟨∅, by simp, ?_, fun k idx => ?_⟩
    · intro P hP
      rw [map_one, Ideal.span_singleton_one, ← Ideal.one_eq_top,
        UniqueFactorizationMonoid.normalizedFactors_one] at hP
      exact absurd hP (Multiset.notMem_zero P)
    · rw [map_one, Ideal.span_singleton_one, ← Ideal.one_eq_top, nfCount_one, nfCount_one]
  · rintro s₁ s₂ hs₁ hs₂ ⟨K₁, hK₁, hsup₁, hbal₁⟩ ⟨K₂, hK₂, hsup₂, hbal₂⟩
    have h1 : Ideal.span ({iota0 s₁} : Set E0) ≠ ⊥ :=
      span_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp
        (sMonE_le_nzd J ⟨s₁, hs₁, rfl⟩))
    have h2 : Ideal.span ({iota0 s₂} : Set E0) ≠ ⊥ :=
      span_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp
        (sMonE_le_nzd J ⟨s₂, hs₂, rfl⟩))
    have hspan_mul : Ideal.span ({iota0 (s₁ * s₂)} : Set E0) =
        Ideal.span ({iota0 s₁} : Set E0) * Ideal.span ({iota0 s₂} : Set E0) := by
      rw [map_mul, Ideal.span_singleton_mul_span_singleton]
    refine ⟨K₁ ∪ K₂, by simp [hK₁, hK₂], ?_, ?_⟩
    · intro P hP
      rw [hspan_mul, UniqueFactorizationMonoid.normalizedFactors_mul h1 h2,
        Multiset.mem_add] at hP
      rcases hP with hP | hP
      · rcases hsup₁ P hP with ⟨k, hk, idx, rfl⟩
        exact ⟨k, Finset.mem_union_left K₂ hk, idx, rfl⟩
      · rcases hsup₂ P hP with ⟨k, hk, idx, rfl⟩
        exact ⟨k, Finset.mem_union_right K₁ hk, idx, rfl⟩
    · intro k idx
      rw [hspan_mul, nfCount_mul _ h1 h2, nfCount_mul _ h1 h2, hbal₁ k idx, hbal₂ k idx]

private abbrev DJ (J : Set ℕ) : Type := Localization (sMon J)
private abbrev EJ (J : Set ℕ) : Type := Localization (sMonE J)
private abbrev KJ (J : Set ℕ) : Type := FractionRing (DJ J)
private abbrev LJ (J : Set ℕ) : Type := FractionRing (EJ J)

private noncomputable instance instIsDomainDJ (J : Set ℕ) : IsDomain (DJ J) :=
  IsLocalization.isDomain_localization (sMon_le_nzd J)

private noncomputable instance instIsDomainEJ (J : Set ℕ) : IsDomain (EJ J) :=
  IsLocalization.isDomain_localization (sMonE_le_nzd J)

private noncomputable instance instIsDedekindDJ (J : Set ℕ) : IsDedekindDomain (DJ J) :=
  IsLocalization.isDedekindDomain D0 (sMon_le_nzd J) (DJ J)

private noncomputable instance instIsDedekindEJ (J : Set ℕ) : IsDedekindDomain (EJ J) :=
  IsLocalization.isDedekindDomain E0 (sMonE_le_nzd J) (EJ J)

private noncomputable def iotaJHom (J : Set ℕ) : DJ J →+* EJ J :=
  IsLocalization.map (EJ J) iota0 (Submonoid.le_comap_map (sMon J))

private noncomputable instance instAlgebraDJEJ (J : Set ℕ) : Algebra (DJ J) (EJ J) :=
  (iotaJHom J).toAlgebra

private lemma algebraMap_DJ_EJ_mk (J : Set ℕ) (d : D0) (s : sMon J) :
    algebraMap (DJ J) (EJ J) (Localization.mk d s) =
      Localization.mk (iota0 d) ⟨iota0 s.1, Submonoid.mem_map.mpr ⟨s.1, s.2, rfl⟩⟩ := by
  change iotaJHom J (Localization.mk d s) = _
  simp [iotaJHom, Localization.mk_eq_mk', IsLocalization.map_mk']

private lemma algebraMap_DJ_EJ_injective (J : Set ℕ) :
    Function.Injective (algebraMap (DJ J) (EJ J)) := by
  refine (RingHom.injective_iff_ker_eq_bot _).mpr (eq_bot_iff.mpr fun z hz => ?_)
  induction z using Localization.induction_on with
  | H p =>
    rcases p with ⟨d, s⟩
    change algebraMap (DJ J) (EJ J) (Localization.mk d s) = 0 at hz
    rw [algebraMap_DJ_EJ_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hz
    rcases hz with ⟨⟨_, t, ht, rfl⟩, hmul⟩
    have h0 : iota0 (t * d) = 0 := by simpa [map_mul] using hmul
    have htd : t * d = 0 := iota0_injective (by simpa using h0)
    have ht0 : t ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (sMon_le_nzd J ht)
    have hd0 : d = 0 := (mul_eq_zero.mp htd).resolve_left ht0
    simp [hd0, Localization.mk_zero]

private noncomputable instance instTorsionFreeDJEJ (J : Set ℕ) :
    Module.IsTorsionFree (DJ J) (EJ J) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap_DJ_EJ_injective J)

private lemma charZero_DJ (J : Set ℕ) : CharZero (DJ J) := by
  have hinjD0 : Function.Injective (algebraMap D0 (DJ J)) :=
    IsLocalization.injective (DJ J) (sMon_le_nzd J)
  have hinjR : Function.Injective ((algebraMap D0 (DJ J)).comp (algebraMap ℝ D0)) :=
    hinjD0.comp (FaithfulSMul.algebraMap_injective ℝ D0)
  exact (RingHom.charZero_iff hinjR).mp inferInstance

private lemma not_isField_DJ (J : Set ℕ) : ¬ IsField (DJ J) := by
  intro hf
  let _ : Field (DJ J) := hf.toField
  have hev0_sMon : ∀ s ∈ sMon J, evalE0 (a := (0 : ℂ)) (b := (0 : ℂ)) (by norm_num) (iota0 s) = 1 :=
    fun s hs => Submonoid.closure_induction
      (by
        rintro _ ⟨k, _, rfl⟩
        simp [iota0_pElem, evalE0_x, evalE0_C])
      (by simp)
      (fun u v _ _ hu hv => by rw [map_mul, map_mul, hu, hv, mul_one]) hs
  have hx0 : algebraMap D0 (DJ J) xD0 ≠ 0 := by
    intro h0
    have hxD : xD0 = 0 := IsLocalization.injective (DJ J) (sMon_le_nzd J) (by simpa using h0)
    have := congr_arg iota0 hxD
    rw [iota0_xD0, map_zero] at this
    apply WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero (W' := wCurve ℂ) 0
    simpa [WeierstrassCurve.Affine.CoordinateRing.XClass, xE0] using this
  rcases isUnit_iff_exists_inv.mp (IsUnit.mk0 _ hx0) with ⟨w, hw⟩
  induction w using Localization.induction_on with
  | H p =>
    rcases p with ⟨d, s⟩
    have hmul : algebraMap D0 (DJ J) (xD0 * d) = algebraMap D0 (DJ J) s.1 := by
      have h1 : Localization.mk xD0 1 * Localization.mk d s = 1 := hw
      rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk',
        IsLocalization.mk'_eq_iff_eq_mul, one_mul] at h1
      exact h1
    have hxd : xD0 * d = s.1 := IsLocalization.injective (DJ J) (sMon_le_nzd J) hmul
    have hev := congr_arg
      (fun z : D0 => evalE0 (a := (0 : ℂ)) (b := (0 : ℂ)) (by norm_num) (iota0 z)) hxd
    rw [hev0_sMon s.1 s.2, map_mul, map_mul, iota0_xD0, evalE0_x, zero_mul] at hev
    exact zero_ne_one hev

private noncomputable def sigmaJHom (J : Set ℕ) : EJ J →+* EJ J :=
  IsLocalization.map (M := sMonE J) (T := sMonE J) (EJ J) sigma0.toRingHom (by
    intro x hx
    rcases (Submonoid.mem_map (f := iota0)).mp hx with ⟨d, hd, rfl⟩
    change sigma0 (iota0 d) ∈ sMonE J
    rw [sigma0_iota0]
    exact Submonoid.mem_map.mpr ⟨d, hd, rfl⟩)

private lemma sigmaJHom_mk (J : Set ℕ) (z : E0) (s : sMonE J) :
    sigmaJHom J (Localization.mk z s) =
      Localization.mk (sigma0 z) ⟨sigma0 s.1, by
        rcases Submonoid.mem_map.mp s.2 with ⟨d, hd, heq⟩
        rw [← heq, sigma0_iota0]
        exact Submonoid.mem_map.mpr ⟨d, hd, rfl⟩⟩ := by
  simp only [sigmaJHom, Localization.mk_eq_mk']
  exact IsLocalization.map_mk' _ _ _

private lemma sigmaJHom_invol (J : Set ℕ) (w : EJ J) : sigmaJHom J (sigmaJHom J w) = w := by
  induction w using Localization.induction_on with
  | H p =>
    rcases p with ⟨z, s⟩
    rw [sigmaJHom_mk, sigmaJHom_mk]
    have hs : sigma0 (sigma0 s.1) = s.1 := sigma0Hom_invol s.1
    have hz : sigma0 (sigma0 z) = z := sigma0Hom_invol z
    simp [Localization.mk_eq_mk', hz, hs]

private noncomputable def sigmaJ (J : Set ℕ) : EJ J ≃+* EJ J :=
  { sigmaJHom J with
    invFun := sigmaJHom J
    left_inv := sigmaJHom_invol J
    right_inv := sigmaJHom_invol J }

private lemma sigmaJ_invol (J : Set ℕ) :
    (sigmaJ J).trans (sigmaJ J) = RingEquiv.refl (EJ J) :=
  RingEquiv.ext (sigmaJHom_invol J)

private lemma sigmaJ_fix_DJ (J : Set ℕ) (a : DJ J) :
    sigmaJ J (algebraMap (DJ J) (EJ J) a) = algebraMap (DJ J) (EJ J) a := by
  induction a using Localization.induction_on with
  | H p =>
    rcases p with ⟨d, s⟩
    rw [algebraMap_DJ_EJ_mk]
    change sigmaJHom J _ = _
    rw [sigmaJHom_mk]
    simp [Localization.mk_eq_mk', sigma0_iota0]

private noncomputable def jEJ (J : Set ℕ) : EJ J :=
  algebraMap E0 (EJ J) iE0

private lemma jEJ_sq (J : Set ℕ) : jEJ J ^ 2 = -1 := by
  rw [jEJ, ← map_pow, iE0_sq, map_neg, map_one]

private lemma sigmaJ_jEJ (J : Set ℕ) : sigmaJ J (jEJ J) = -jEJ J := by
  change sigmaJHom J (Localization.mk iE0 1) = -Localization.mk iE0 1
  rw [sigmaJHom_mk, sigma0_iE0, Localization.mk_eq_mk', ← IsLocalization.mk'_neg]
  congr 1
  exact Subtype.ext (map_one sigma0)

private lemma EJ_span_DJ (J : Set ℕ) (w : EJ J) :
    ∃ a b : DJ J, w = algebraMap (DJ J) (EJ J) a + algebraMap (DJ J) (EJ J) b * jEJ J := by
  induction w using Localization.induction_on with
  | H p =>
    rcases p with ⟨z, ⟨_, s, hs, rfl⟩⟩
    rcases E0_decomp z with ⟨a, b, rfl⟩
    refine ⟨Localization.mk a ⟨s, hs⟩, Localization.mk b ⟨s, hs⟩, ?_⟩
    rw [algebraMap_DJ_EJ_mk, algebraMap_DJ_EJ_mk]
    change _ = _ + _ * Localization.mk iE0 1
    rw [Localization.mk_mul, mul_one, Localization.add_mk_self]

private lemma isUnit_two_DJ (J : Set ℕ) : IsUnit (2 : DJ J) := by
  have h : IsUnit ((algebraMap D0 (DJ J)).comp (algebraMap ℝ D0) 2) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).map _
  rwa [map_ofNat] at h

private noncomputable def kToLHom (J : Set ℕ) : KJ J →+* LJ J :=
  IsFractionRing.map (algebraMap_DJ_EJ_injective J)

private noncomputable instance instAlgebraKJLJ (J : Set ℕ) : Algebra (KJ J) (LJ J) :=
  (kToLHom J).toAlgebra

private lemma algebraMap_DJ_KJ_LJ (J : Set ℕ) (d : DJ J) :
    algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) d) =
      algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) d) := by
  change kToLHom J (algebraMap (DJ J) (KJ J) d) =
    algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) d)
  dsimp only [kToLHom, IsFractionRing.map]
  exact IsLocalization.map_eq _ d

private instance instScalarTowerDJKJLJ (J : Set ℕ) : IsScalarTower (DJ J) (KJ J) (LJ J) :=
  ⟨fun d x y => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      map_mul, algebraMap_DJ_KJ_LJ, ← IsScalarTower.algebraMap_apply (DJ J) (EJ J) (LJ J),
      mul_assoc]⟩

private noncomputable def basisKJLJ (J : Set ℕ) : Module.Basis (Fin 2) (KJ J) (LJ J) := by
  let jL : LJ J := algebraMap (EJ J) (LJ J) (jEJ J)
  let v : Fin 2 → LJ J := ![1, jL]
  have hli : LinearIndependent (KJ J) v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    rw [Fin.sum_univ_two] at hc
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hc
    rcases IsLocalization.surj (DJ J)⁰ (c 0) with ⟨⟨a₀, s₀⟩, hs₀⟩
    rcases IsLocalization.surj (DJ J)⁰ (c 1) with ⟨⟨a₁, s₁⟩, hs₁⟩
    have hmul : algebraMap (KJ J) (LJ J) (c 0 * algebraMap (DJ J) (KJ J) (s₀.1 * s₁.1)) +
        algebraMap (KJ J) (LJ J) (c 1 * algebraMap (DJ J) (KJ J) (s₀.1 * s₁.1)) * jL = 0 := by
      have := congr_arg
        (· * algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) (s₀.1 * s₁.1))) hc
      simp only [zero_mul, map_mul] at this ⊢
      linear_combination this
    have hc0s : c 0 * algebraMap (DJ J) (KJ J) (s₀.1 * s₁.1) =
        algebraMap (DJ J) (KJ J) (a₀ * s₁.1) := by
      rw [map_mul, ← mul_assoc, hs₀, map_mul]
    have hc1s : c 1 * algebraMap (DJ J) (KJ J) (s₀.1 * s₁.1) =
        algebraMap (DJ J) (KJ J) (a₁ * s₀.1) := by
      rw [map_mul, mul_left_comm, hs₁, map_mul, mul_comm]
    rw [hc0s, hc1s] at hmul
    have hej : algebraMap (DJ J) (EJ J) (a₀ * s₁.1) +
        algebraMap (DJ J) (EJ J) (a₁ * s₀.1) * jEJ J = 0 := by
      apply IsFractionRing.injective (EJ J) (LJ J)
      rw [map_zero, map_add, map_mul (algebraMap (EJ J) (LJ J)),
        ← IsScalarTower.algebraMap_apply (DJ J) (EJ J) (LJ J),
        ← IsScalarTower.algebraMap_apply (DJ J) (EJ J) (LJ J),
        IsScalarTower.algebraMap_apply (DJ J) (KJ J) (LJ J),
        IsScalarTower.algebraMap_apply (DJ J) (KJ J) (LJ J)]
      exact hmul
    have hσej := congr_arg (sigmaJ J) hej
    rw [map_zero, map_add, sigmaJ_fix_DJ, map_mul (sigmaJ J), sigmaJ_fix_DJ, sigmaJ_jEJ] at hσej
    have h2a0 : algebraMap (DJ J) (EJ J) (2 * (a₀ * s₁.1)) = 0 := by
      rw [map_mul, map_ofNat]
      linear_combination hej + hσej
    have h2a1 : algebraMap (DJ J) (EJ J) (2 * (a₁ * s₀.1)) * jEJ J = 0 := by
      rw [map_mul, map_ofNat]
      linear_combination hej - hσej
    have hj_ne : jEJ J ≠ 0 := fun h0 => by
      have := jEJ_sq J
      simp [h0] at this
    have ha0 : a₀ = 0 := by
      have h1 : a₀ * s₁.1 = 0 := (isUnit_two_DJ J).mul_left_cancel
        (algebraMap_DJ_EJ_injective J (by simpa using h2a0))
      exact (mul_eq_zero.mp h1).resolve_right (mem_nonZeroDivisors_iff_ne_zero.mp s₁.2)
    have ha1 : a₁ = 0 := by
      have h0 : algebraMap (DJ J) (EJ J) (2 * (a₁ * s₀.1)) = 0 :=
        (mul_eq_zero.mp h2a1).resolve_right hj_ne
      have h1 : a₁ * s₀.1 = 0 := (isUnit_two_DJ J).mul_left_cancel
        (algebraMap_DJ_EJ_injective J (by simpa using h0))
      exact (mul_eq_zero.mp h1).resolve_right (mem_nonZeroDivisors_iff_ne_zero.mp s₀.2)
    have hs0_ne : algebraMap (DJ J) (KJ J) s₀.1 ≠ 0 :=
      IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ (fun _ => id) s₀.2
    have hs1_ne : algebraMap (DJ J) (KJ J) s₁.1 ≠ 0 :=
      IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ (fun _ => id) s₁.2
    intro i
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (by rw [hs₀, ha0, map_zero])).resolve_right hs0_ne
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (by rw [hs₁, ha1, map_zero])).resolve_right hs1_ne
    fin_cases i
    · exact hc0
    · exact hc1
  have hsp : ⊤ ≤ Submodule.span (KJ J) (Set.range v) := by
    intro α _
    rcases IsLocalization.surj (EJ J)⁰ α with ⟨⟨z, w⟩, hzw⟩
    have hw0 : (w : EJ J) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp w.2
    have hσw0 : sigmaJ J w.1 ≠ 0 := fun h =>
      hw0 ((sigmaJ J).injective (by rw [map_zero]; exact h))
    have hnorm_fix : sigmaJ J (w.1 * sigmaJ J w.1) = w.1 * sigmaJ J w.1 := by
      have hinv : sigmaJ J (sigmaJ J w.1) = w.1 := RingEquiv.ext_iff.mp (sigmaJ_invol J) w.1
      rw [map_mul, hinv, mul_comm]
    rcases fixed_elem_mem_range (isUnit_two_DJ J) (jEJ_sq J) (EJ_span_DJ J)
      (sigmaJ J) (sigmaJ_fix_DJ J) (sigmaJ_jEJ J) (w.1 * sigmaJ J w.1) with ⟨dn, bn, _, hbn, hdn⟩
    have hbn0 : algebraMap (DJ J) (EJ J) bn = 0 := by
      rw [hbn, map_neg, map_mul, sigmaJ_jEJ, hnorm_fix]
      ring
    have hdn_eq : w.1 * sigmaJ J w.1 = algebraMap (DJ J) (EJ J) dn := by
      rw [hdn, hbn0, zero_mul, add_zero]
    have hdn0 : dn ≠ 0 := fun h => mul_ne_zero hw0 hσw0 (by simp [hdn_eq, h])
    rcases EJ_span_DJ J (z * sigmaJ J w.1) with ⟨a, b, hab⟩
    let c0 : KJ J := algebraMap (DJ J) (KJ J) a * (algebraMap (DJ J) (KJ J) dn)⁻¹
    let c1 : KJ J := algebraMap (DJ J) (KJ J) b * (algebraMap (DJ J) (KJ J) dn)⁻¹
    have hdnK : algebraMap (DJ J) (KJ J) dn ≠ 0 := fun h =>
      hdn0 (IsFractionRing.injective (DJ J) (KJ J) (by simpa using h))
    have hdnL : algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) dn) ≠ 0 := by
      change algebraMap (DJ J) (LJ J) dn ≠ 0
      rw [IsScalarTower.algebraMap_apply (DJ J) (KJ J) (LJ J)]
      exact fun h => hdnK ((algebraMap (KJ J) (LJ J)).injective (by simpa using h))
    have hα : α = c0 • v 0 + c1 • v 1 := by
      apply mul_right_cancel₀ hdnL
      have hlhs : α * algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) dn) =
          algebraMap (EJ J) (LJ J) (z * sigmaJ J w.1) := by
        rw [← hdn_eq, map_mul (algebraMap (EJ J) (LJ J)), ← mul_assoc, hzw]
        exact (map_mul (algebraMap (EJ J) (LJ J)) z (sigmaJ J w.1)).symm
      have hrhs : (c0 • v 0 + c1 • v 1) *
          algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) dn) =
          algebraMap (EJ J) (LJ J) (z * sigmaJ J w.1) := by
        have hdn_eq' : algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) dn) =
            algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) dn) := by
          rw [← IsScalarTower.algebraMap_apply (DJ J) (EJ J) (LJ J),
            IsScalarTower.algebraMap_apply (DJ J) (KJ J) (LJ J)]
        have hinv : algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) dn)⁻¹ *
            algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) dn) = 1 := by
          rw [hdn_eq', ← map_mul, inv_mul_cancel₀ hdnK, map_one]
        simp only [v, c0, c1, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
          mul_one, add_mul, map_mul]
        calc
          algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) a) *
                algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) dn)⁻¹ *
              algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) dn) +
            algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) b) *
                algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) dn)⁻¹ * jL *
              algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) dn)
              = algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) a) *
                  (algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) dn)⁻¹ *
                    algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) dn)) +
                algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) b) *
                  (algebraMap (KJ J) (LJ J) (algebraMap (DJ J) (KJ J) dn)⁻¹ *
                    algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) dn)) * jL := by ring
          _ = algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) a) +
                algebraMap (EJ J) (LJ J) (algebraMap (DJ J) (EJ J) b) * jL := by
              rw [hinv, mul_one, mul_one,
                ← IsScalarTower.algebraMap_apply (DJ J) (KJ J) (LJ J),
                ← IsScalarTower.algebraMap_apply (DJ J) (KJ J) (LJ J),
                IsScalarTower.algebraMap_apply (DJ J) (EJ J) (LJ J),
                IsScalarTower.algebraMap_apply (DJ J) (EJ J) (LJ J)]
          _ = algebraMap (EJ J) (LJ J) z * algebraMap (EJ J) (LJ J) (sigmaJ J w.1) := by
              rw [← map_mul (algebraMap (EJ J) (LJ J)) (algebraMap (DJ J) (EJ J) b) (jEJ J),
                ← map_add, ← hab, map_mul]
      exact hlhs.trans hrhs.symm
    rw [hα]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c0 (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ c1 (Submodule.subset_span ⟨1, rfl⟩))
  exact Module.Basis.mk hli hsp

private noncomputable instance instModuleFiniteKJLJ (J : Set ℕ) : Module.Finite (KJ J) (LJ J) :=
  Module.Finite.of_basis (basisKJLJ J)

private lemma finrank_KJLJ (J : Set ℕ) : Module.finrank (KJ J) (LJ J) = 2 := by
  rw [Module.finrank_eq_card_basis (basisKJLJ J), Fintype.card_fin]

private noncomputable def integralClosureEquivEJ (J : Set ℕ) :
    integralClosure (DJ J) (LJ J) ≃ₐ[DJ J] EJ J := by
  have hmem : ∀ w : EJ J, IsIntegral (DJ J) (algebraMap (EJ J) (LJ J) w) := by
    intro w
    rcases EJ_span_DJ J w with ⟨a, b, rfl⟩
    rw [map_add, map_mul]
    have hj_int : IsIntegral (DJ J) (algebraMap (EJ J) (LJ J) (jEJ J)) :=
      ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, by
        simp [← map_pow, jEJ_sq]⟩
    exact isIntegral_algebraMap.add (isIntegral_algebraMap.mul hj_int)
  let g : EJ J →ₐ[DJ J] integralClosure (DJ J) (LJ J) :=
    { toFun := fun w => ⟨algebraMap (EJ J) (LJ J) w, hmem w⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      commutes' := fun d => Subtype.ext rfl }
  have hbij : Function.Bijective g := by
    refine ⟨fun x y h => IsFractionRing.injective (EJ J) (LJ J) (congr_arg Subtype.val h), ?_⟩
    rintro ⟨α, hα⟩
    have hαE : IsIntegral (EJ J) α := IsIntegral.tower_top hα
    rcases (isIntegrallyClosed_iff (LJ J)).mp
      (inferInstance : IsIntegrallyClosed (EJ J)) hαE with ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  exact (AlgEquiv.ofBijective g hbij).symm

private noncomputable instance instTorsionFreeIntClosure (J : Set ℕ) :
    Module.IsTorsionFree (DJ J) (integralClosure (DJ J) (LJ J)) := by
  refine Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b hab => ?_
  apply algebraMap_DJ_EJ_injective J
  have h := congr_arg (integralClosureEquivEJ J) hab
  simpa [AlgEquiv.commutes] using h

private lemma isDedekind_intClosure (J : Set ℕ) :
    IsDedekindDomain (integralClosure (DJ J) (LJ J)) := by
  let e : integralClosure (DJ J) (LJ J) ≃+* EJ J := (integralClosureEquivEJ J).toRingEquiv
  have _ : IsNoetherianRing (integralClosure (DJ J) (LJ J)) :=
    isNoetherianRing_of_ringEquiv (EJ J) e.symm
  have _ : Ring.DimensionLEOne (integralClosure (DJ J) (LJ J)) :=
    ⟨fun {p} hp0 hpp => by
      have hq0 : Ideal.map e.toRingHom p ≠ ⊥ := fun h =>
        hp0 (eq_bot_iff.mpr fun x hx => by
          have : e x ∈ (⊥ : Ideal (EJ J)) := h ▸ Ideal.mem_map_of_mem e.toRingHom hx
          exact e.injective (by simpa using this))
      have hqp : (Ideal.map e.toRingHom p).IsPrime := Ideal.map_isPrime_of_equiv e
      have hqm : (Ideal.map e.toRingHom p).IsMaximal :=
        Ring.DimensionLEOne.maximalOfPrime hq0 hqp
      refine ⟨⟨fun htop => hqm.ne_top (eq_top_iff.mpr fun y _ => by
        obtain ⟨x, rfl⟩ := e.surjective y
        exact Ideal.mem_map_of_mem e.toRingHom (htop.symm ▸ Submodule.mem_top)),
        fun I hI => eq_top_iff.mpr fun x _ => ?_⟩⟩
      have hlt : Ideal.map e.toRingHom p < Ideal.map e.toRingHom I :=
        lt_of_le_of_ne (Ideal.map_mono (le_of_lt hI)) fun heq => by
          rcases SetLike.exists_of_lt hI with ⟨z, hzI, hzp⟩
          have : e z ∈ Ideal.map e.toRingHom p := heq ▸ Ideal.mem_map_of_mem e.toRingHom hzI
          rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp this with
            ⟨w, hwp, hwz⟩
          exact hzp (e.injective hwz ▸ hwp)
      have hItop : Ideal.map e.toRingHom I = ⊤ := hqm.out.2 _ hlt
      have : e x ∈ Ideal.map e.toRingHom I := hItop.symm ▸ Submodule.mem_top
      rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp this with ⟨w, hwI, hwx⟩
      exact e.injective hwx ▸ hwI⟩
  have _ : IsIntegrallyClosed (integralClosure (DJ J) (LJ J)) :=
    (isIntegrallyClosed_iff (FractionRing (integralClosure (DJ J) (LJ J)))).mpr fun {α} hα => by
      let fK : FractionRing (integralClosure (DJ J) (LJ J)) ≃+* LJ J :=
        IsFractionRing.ringEquivOfRingEquiv e
      rcases hα with ⟨P, hPm, hPev⟩
      have hβ : IsIntegral (EJ J) (fK α) := by
        refine ⟨P.map e.toRingHom, hPm.map e.toRingHom, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap (EJ J) (LJ J)).comp e.toRingHom =
            fK.toRingHom.comp
              (algebraMap (integralClosure (DJ J) (LJ J))
                (FractionRing (integralClosure (DJ J) (LJ J)))) := by
          ext r
          exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap e r).symm
        change Polynomial.eval₂ ((algebraMap (EJ J) (LJ J)).comp e.toRingHom)
          (fK.toRingHom α) P = 0
        rw [hcomp, ← Polynomial.hom_eval₂, hPev, map_zero]
      rcases (isIntegrallyClosed_iff (LJ J)).mp
        (inferInstance : IsIntegrallyClosed (EJ J)) hβ with ⟨y, hy⟩
      refine ⟨e.symm y, fK.injective ?_⟩
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, RingEquiv.apply_symm_apply, hy]
  exact {}

private noncomputable def kerEquivKerEJ (J : Set ℕ) :
    MonoidHom.ker (ClassGroup.extendedHom (DJ J) (integralClosure (DJ J) (LJ J))) ≃*
      MonoidHom.ker (ClassGroup.extendedHom (DJ J) (EJ J)) := by
  let _ : IsDedekindDomain (integralClosure (DJ J) (LJ J)) := isDedekind_intClosure J
  let e : integralClosure (DJ J) (LJ J) ≃ₐ[DJ J] EJ J := integralClosureEquivEJ J
  let _ : Algebra (integralClosure (DJ J) (LJ J)) (EJ J) := e.toAlgHom.toRingHom.toAlgebra
  have _ : Module.IsTorsionFree (integralClosure (DJ J) (LJ J)) (EJ J) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr e.injective
  have _ : IsScalarTower (DJ J) (integralClosure (DJ J) (LJ J)) (EJ J) :=
    IsScalarTower.of_algebraMap_eq fun d => (e.commutes d).symm
  let _ : Algebra (EJ J) (integralClosure (DJ J) (LJ J)) := e.symm.toAlgHom.toRingHom.toAlgebra
  have _ : Module.IsTorsionFree (EJ J) (integralClosure (DJ J) (LJ J)) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr e.symm.injective
  have _ : IsScalarTower (DJ J) (EJ J) (integralClosure (DJ J) (LJ J)) :=
    IsScalarTower.of_algebraMap_eq fun d => (e.symm.commutes d).symm
  have hsame : ∀ x : ClassGroup (DJ J),
      x ∈ MonoidHom.ker (ClassGroup.extendedHom (DJ J) (integralClosure (DJ J) (LJ J))) ↔
        x ∈ MonoidHom.ker (ClassGroup.extendedHom (DJ J) (EJ J)) := by
    intro x
    simp only [MonoidHom.mem_ker]
    constructor <;> intro hx
    · rw [← ClassGroup.extendedHom_comp_apply (DJ J) (integralClosure (DJ J) (LJ J)) (EJ J) x,
        hx, map_one]
    · rw [← ClassGroup.extendedHom_comp_apply (DJ J) (EJ J) (integralClosure (DJ J) (LJ J)) x,
        hx, map_one]
  exact
    { toFun := fun x => ⟨x.1, (hsame x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hsame x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

private lemma finiteType_DJ_range (N : ℕ) :
    let J : Set ℕ := {k : ℕ | k < N}
    ∃ alg : Algebra ℝ (DJ J), @Algebra.FiniteType ℝ (DJ J) _ _ alg := by
  intro J
  let alg : Algebra ℝ (DJ J) := ((algebraMap D0 (DJ J)).comp (algebraMap ℝ D0)).toAlgebra
  refine ⟨alg, ?_⟩
  let _ : Algebra ℝ (DJ J) := alg
  let _ : DecidableEq (DJ J) := Classical.decEq _
  let pinv : Fin N → DJ J := fun k =>
    Localization.mk 1 ⟨pElem k.1, Submonoid.subset_closure ⟨k.1, k.2, rfl⟩⟩
  let gens : Finset (DJ J) :=
    insert (algebraMap D0 (DJ J) xD0)
      (insert (algebraMap D0 (DJ J) yD0) (Finset.univ.image pinv))
  refine ⟨⟨gens, eq_top_iff.mpr fun w _ => ?_⟩⟩
  let Sub : Subalgebra ℝ (DJ J) := Algebra.adjoin ℝ (gens : Set (DJ J))
  have hxS : algebraMap D0 (DJ J) xD0 ∈ Sub :=
    Algebra.subset_adjoin (Finset.mem_insert_self _ _)
  have hyS : algebraMap D0 (DJ J) yD0 ∈ Sub :=
    Algebra.subset_adjoin (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hpolyS : ∀ p : ℝ[X], algebraMap D0 (DJ J) (algebraMap ℝ[X] D0 p) ∈ Sub := by
    intro p
    refine Polynomial.induction_on' p
      (fun p₁ p₂ h₁ h₂ => by simpa [map_add] using Sub.add_mem h₁ h₂) ?_
    intro m c
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    exact Sub.mul_mem (Sub.algebraMap_mem c) (Sub.pow_mem hxS m)
  have hD0S : ∀ d : D0, algebraMap D0 (DJ J) d ∈ Sub := by
    intro d
    let B := WeierstrassCurve.Affine.CoordinateRing.basis (wCurve ℝ)
    have hd : d = algebraMap ℝ[X] D0 (B.repr d 0) +
        algebraMap ℝ[X] D0 (B.repr d 1) * yD0 := by
      have h := (B.sum_repr d).symm
      rw [Fin.sum_univ_two] at h
      simpa [B, yD0, WeierstrassCurve.Affine.CoordinateRing.basis_apply, Algebra.smul_def] using h
    rw [hd, map_add, map_mul]
    exact Sub.add_mem (hpolyS _) (Sub.mul_mem (hpolyS _) hyS)
  have hpinv_mem : ∀ k : Fin N, pinv k ∈ Sub := fun k =>
    Algebra.subset_adjoin (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem pinv (Finset.mem_univ k))))
  have hP : ∀ {s : D0}, s ∈ sMon J → ∃ u ∈ Sub, algebraMap D0 (DJ J) s * u = 1 :=
    fun hs => Submonoid.closure_induction
      (fun _ hx => by
        rcases hx with ⟨k, hk, rfl⟩
        refine ⟨pinv ⟨k, hk⟩, hpinv_mem ⟨k, hk⟩, ?_⟩
        let sk : sMon J := ⟨pElem k, Submonoid.subset_closure ⟨k, hk, rfl⟩⟩
        change Localization.mk (pElem k) 1 * Localization.mk 1 sk = 1
        rw [Localization.mk_mul, mul_one, one_mul]
        exact Localization.mk_self sk)
      ⟨1, Sub.one_mem, by rw [map_one, mul_one]⟩
      (fun s₁ s₂ _ _ ih₁ ih₂ => by
        rcases ih₁ with ⟨u₁, hu₁, he₁⟩
        rcases ih₂ with ⟨u₂, hu₂, he₂⟩
        refine ⟨u₁ * u₂, Sub.mul_mem hu₁ hu₂, ?_⟩
        rw [map_mul]
        calc
          algebraMap D0 (DJ J) s₁ * algebraMap D0 (DJ J) s₂ * (u₁ * u₂)
              = (algebraMap D0 (DJ J) s₁ * u₁) * (algebraMap D0 (DJ J) s₂ * u₂) := by ring
          _ = 1 := by rw [he₁, he₂, mul_one]) hs
  have hsS : ∀ s : sMon J, Localization.mk 1 s ∈ Sub := fun s => by
    rcases hP s.2 with ⟨u, hu, he⟩
    have hs_ne : algebraMap D0 (DJ J) s.1 ≠ 0 := fun h0 => by simp [h0] at he
    have heq : Localization.mk 1 s = u := mul_left_cancel₀ hs_ne (by
      rw [he]
      change Localization.mk s.1 1 * Localization.mk 1 s = 1
      rw [Localization.mk_mul, mul_one, one_mul]
      exact Localization.mk_self s)
    exact heq ▸ hu
  induction w using Localization.induction_on with
  | H p =>
    rcases p with ⟨d, s⟩
    have hw : Localization.mk d s = algebraMap D0 (DJ J) d * Localization.mk 1 s := by
      change Localization.mk d s = Localization.mk d 1 * Localization.mk 1 s
      rw [Localization.mk_mul, mul_one, one_mul]
    rw [hw]
    exact Sub.mul_mem (hD0S d) (hsS s)

/-! #### Explicit unit cocycles in `(EJ J)ˣ` -/

private lemma iota0_pElem_mem_sMonE {J : Set ℕ} {k : ℕ} (hk : k ∈ J) :
    iota0 (pElem k) ∈ sMonE J :=
  Submonoid.mem_map.mpr ⟨pElem k, Submonoid.subset_closure ⟨k, hk, rfl⟩, rfl⟩

private noncomputable def pUnitEJ {J : Set ℕ} {k : ℕ} (hk : k ∈ J) : (EJ J)ˣ :=
  (IsLocalization.map_units (M := sMonE J) (EJ J) ⟨iota0 (pElem k), iota0_pElem_mem_sMonE hk⟩).unit

private lemma pUnitEJ_val {J : Set ℕ} {k : ℕ} (hk : k ∈ J) :
    (pUnitEJ hk : EJ J) = algebraMap E0 (EJ J) (iota0 (pElem k)) :=
  IsUnit.unit_spec _

private noncomputable def xaUnitEJ {J : Set ℕ} {k : ℕ} (hk : k ∈ J) : (EJ J)ˣ :=
  let u := pUnitEJ hk
  let xa : EJ J := algebraMap E0 (EJ J) (xE0 - algebraMap ℂ E0 (aSeq k))
  let xca : EJ J := algebraMap E0 (EJ J) (xE0 - algebraMap ℂ E0 (conjC (aSeq k)))
  have hmul : xa * (xca * ↑u⁻¹) = 1 := by
    rw [← mul_assoc]
    have : xa * xca = (u : EJ J) := by
      dsimp only [xa, xca, u]
      rw [pUnitEJ_val hk, ← map_mul, ← iota0_pElem_factor]
    rw [this, Units.mul_inv]
  ⟨xa, xca * ↑u⁻¹, hmul, mul_comm xa (xca * ↑u⁻¹) ▸ hmul⟩

private noncomputable def xcaUnitEJ {J : Set ℕ} {k : ℕ} (hk : k ∈ J) : (EJ J)ˣ :=
  Units.map (sigmaJ J).toRingHom.toMonoidHom (xaUnitEJ hk)

private lemma xcaUnitEJ_val {J : Set ℕ} {k : ℕ} (hk : k ∈ J) :
    (xcaUnitEJ hk : EJ J) = algebraMap E0 (EJ J) (xE0 - algebraMap ℂ E0 (conjC (aSeq k))) := by
  change sigmaJHom J (Localization.mk (xE0 - algebraMap ℂ E0 (aSeq k)) 1) =
    Localization.mk (xE0 - algebraMap ℂ E0 (conjC (aSeq k))) 1
  rw [sigmaJHom_mk, map_sub, sigma0_xE0, sigma0_algC]
  congr 1
  exact Subtype.ext (map_one sigma0)

private lemma sigmaJ_map_E0 (J : Set ℕ) (z : E0) :
    sigmaJ J (algebraMap E0 (EJ J) z) = algebraMap E0 (EJ J) (sigma0 z) := by
  change sigmaJHom J (Localization.mk z 1) = Localization.mk (sigma0 z) 1
  rw [sigmaJHom_mk]
  congr 1
  exact Subtype.ext (map_one sigma0)

private noncomputable def qNum (k₀ k : ℕ) : E0 :=
  xE0 ^ 2 + 1 +
    algebraMap ℂ E0 (Complex.I * (((tSeq k₀ : ℝ) : ℂ) - ((tSeq k : ℝ) : ℂ))) * yE0 +
    algebraMap ℂ E0 (((tSeq k₀ : ℝ) : ℂ) * ((tSeq k : ℝ) : ℂ)) * xE0

private lemma qNum_mul_ell (k₀ k : ℕ) :
    qNum k₀ k * ellElem k₀ = iota0 (pElem k₀) * ellElem k := by
  simp only [qNum, ellElem, iota0_pElem]
  have h1 : algebraMap ℂ E0 (Complex.I * (((tSeq k₀ : ℝ) : ℂ) - ((tSeq k : ℝ) : ℂ))) *
      algebraMap ℂ E0 (Complex.I * ((tSeq k₀ : ℝ) : ℂ)) =
      -algebraMap ℂ E0 ((((tSeq k₀ : ℝ) : ℂ) - ((tSeq k : ℝ) : ℂ)) * ((tSeq k₀ : ℝ) : ℂ)) := by
    rw [← map_mul, ← map_neg]
    congr 1
    calc
      Complex.I * (((tSeq k₀ : ℝ) : ℂ) - ((tSeq k : ℝ) : ℂ)) *
          (Complex.I * ((tSeq k₀ : ℝ) : ℂ))
          = Complex.I ^ 2 *
            ((((tSeq k₀ : ℝ) : ℂ) - ((tSeq k : ℝ) : ℂ)) * ((tSeq k₀ : ℝ) : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  simp only [map_mul, map_sub, map_pow] at h1 ⊢
  calc
    (xE0 ^ 2 + 1 +
        algebraMap ℂ E0 Complex.I *
          (algebraMap ℂ E0 ↑(tSeq k₀) - algebraMap ℂ E0 ↑(tSeq k)) * yE0 +
        algebraMap ℂ E0 ↑(tSeq k₀) * algebraMap ℂ E0 ↑(tSeq k) * xE0) *
      (yE0 - algebraMap ℂ E0 Complex.I * algebraMap ℂ E0 ↑(tSeq k₀) * xE0)
        = (xE0 ^ 2 + 1) * yE0 -
          algebraMap ℂ E0 Complex.I * algebraMap ℂ E0 ↑(tSeq k₀) * xE0 * (xE0 ^ 2 + 1) +
          algebraMap ℂ E0 Complex.I *
            (algebraMap ℂ E0 ↑(tSeq k₀) - algebraMap ℂ E0 ↑(tSeq k)) * yE0 ^ 2 -
          (algebraMap ℂ E0 Complex.I *
            (algebraMap ℂ E0 ↑(tSeq k₀) - algebraMap ℂ E0 ↑(tSeq k)) *
            (algebraMap ℂ E0 Complex.I * algebraMap ℂ E0 ↑(tSeq k₀))) * (xE0 * yE0) +
          algebraMap ℂ E0 ↑(tSeq k₀) * algebraMap ℂ E0 ↑(tSeq k) * (xE0 * yE0) -
          algebraMap ℂ E0 Complex.I * algebraMap ℂ E0 ↑(tSeq k₀) ^ 2 *
            algebraMap ℂ E0 ↑(tSeq k) * xE0 ^ 2 := by ring
    _ = _ := by
        rw [h1, yE0_sq]
        ring

private noncomputable def uCocycle {J : Set ℕ} {k₀ k : ℕ} (hk₀ : k₀ ∈ J) (hk : k ∈ J) :
    normOneSubgrp (sigmaJ J) := by
  let q1 : EJ J := algebraMap E0 (EJ J) (qNum k₀ k) * ↑(pUnitEJ hk₀)⁻¹
  let q2 : EJ J := algebraMap E0 (EJ J) (qNum k k₀) * ↑(pUnitEJ hk)⁻¹
  have hell0 : algebraMap E0 (EJ J) (ellElem k₀) ≠ 0 := fun h =>
    ellElem_ne_zero k₀ (IsLocalization.injective (EJ J) (sMonE_le_nzd J) (by simpa using h))
  have hq1_ell : q1 * algebraMap E0 (EJ J) (ellElem k₀) = algebraMap E0 (EJ J) (ellElem k) := by
    dsimp [q1]
    rw [mul_right_comm, ← map_mul, qNum_mul_ell, map_mul]
    change algebraMap E0 (EJ J) (iota0 (pElem k₀)) * _ * ↑(pUnitEJ hk₀)⁻¹ = _
    have hp : algebraMap E0 (EJ J) (iota0 (pElem k₀)) = (pUnitEJ hk₀ : EJ J) :=
      (pUnitEJ_val hk₀).symm
    rw [hp, mul_right_comm, Units.mul_inv, one_mul]
  have hq2_ell : q2 * algebraMap E0 (EJ J) (ellElem k) = algebraMap E0 (EJ J) (ellElem k₀) := by
    dsimp [q2]
    rw [mul_right_comm, ← map_mul, qNum_mul_ell, map_mul]
    have hp : algebraMap E0 (EJ J) (iota0 (pElem k)) = (pUnitEJ hk : EJ J) :=
      (pUnitEJ_val hk).symm
    rw [hp, mul_right_comm, Units.mul_inv, one_mul]
  have hq12 : q1 * q2 = 1 := by
    apply mul_right_cancel₀ hell0
    rw [one_mul, mul_comm q1 q2, mul_assoc, hq1_ell, hq2_ell]
  let qU : (EJ J)ˣ := ⟨q1, q2, hq12, mul_comm q1 q2 ▸ hq12⟩
  let u : (EJ J)ˣ := qU * xcaUnitEJ hk₀ * (xcaUnitEJ hk)⁻¹
  have hcross : (u : EJ J) *
      (algebraMap E0 (EJ J) (ellElem k₀) * (xcaUnitEJ hk : EJ J)) =
      algebraMap E0 (EJ J) (ellElem k) * (xcaUnitEJ hk₀ : EJ J) := by
    have : (u : EJ J) = q1 * (xcaUnitEJ hk₀ : EJ J) * ↑(xcaUnitEJ hk)⁻¹ := rfl
    rw [this]
    calc
      q1 * (xcaUnitEJ hk₀ : EJ J) * ↑(xcaUnitEJ hk)⁻¹ *
          (algebraMap E0 (EJ J) (ellElem k₀) * (xcaUnitEJ hk : EJ J))
          = (q1 * algebraMap E0 (EJ J) (ellElem k₀)) * (xcaUnitEJ hk₀ : EJ J) *
            (↑(xcaUnitEJ hk)⁻¹ * (xcaUnitEJ hk : EJ J)) := by ring
      _ = algebraMap E0 (EJ J) (ellElem k) * (xcaUnitEJ hk₀ : EJ J) := by
          rw [hq1_ell, Units.inv_mul, mul_one]
  refine ⟨u, ?_⟩
  rw [mem_normOneSubgrp]
  ext
  change (u : EJ J) * sigmaJ J (u : EJ J) = 1
  have hσcross := congr_arg (sigmaJ J) hcross
  simp only [map_mul, sigmaJ_map_E0, xcaUnitEJ_val] at hcross hσcross
  have hσca : ∀ m, sigma0 (xE0 - algebraMap ℂ E0 (conjC (aSeq m))) =
      xE0 - algebraMap ℂ E0 (aSeq m) := fun m => by
    rw [map_sub, sigma0_xE0, sigma0_algC, Complex.conj_conj]
  rw [hσca k, hσca k₀] at hσcross
  let D_common : E0 := xE0 * iota0 (pElem k₀) * iota0 (pElem k)
  have hD_ne : algebraMap E0 (EJ J) D_common ≠ 0 := by
    intro h0
    have hD0 : D_common = 0 := IsLocalization.injective (EJ J) (sMonE_le_nzd J) (by simpa using h0)
    have hx0 : xE0 ≠ 0 := by
      simpa [WeierstrassCurve.Affine.CoordinateRing.XClass, xE0] using
        WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero (W' := wCurve ℂ) 0
    have hp0 : iota0 (pElem k₀) ≠ 0 :=
      fun h => pElem_ne_zero k₀ (iota0_injective (by simpa using h))
    have hpk : iota0 (pElem k) ≠ 0 :=
      fun h => pElem_ne_zero k (iota0_injective (by simpa using h))
    exact mul_ne_zero (mul_ne_zero hx0 hp0) hpk hD0
  apply mul_right_cancel₀ hD_ne
  have hL : D_common =
      (ellElem k₀ * sigma0 (ellElem k₀)) *
        ((xE0 - algebraMap ℂ E0 (aSeq k)) * (xE0 - algebraMap ℂ E0 (conjC (aSeq k)))) := by
    rw [ellElem_mul_sigma0, ← iota0_pElem_factor]
  have hR : D_common =
      (ellElem k * sigma0 (ellElem k)) *
        ((xE0 - algebraMap ℂ E0 (aSeq k₀)) * (xE0 - algebraMap ℂ E0 (conjC (aSeq k₀)))) := by
    rw [ellElem_mul_sigma0, ← iota0_pElem_factor]
    dsimp [D_common]
    ring
  calc
    (u : EJ J) * sigmaJ J (u : EJ J) * algebraMap E0 (EJ J) D_common
        = ((u : EJ J) * (algebraMap E0 (EJ J) (ellElem k₀) *
            algebraMap E0 (EJ J) (xE0 - algebraMap ℂ E0 (conjC (aSeq k))))) *
          (sigmaJ J (u : EJ J) * (algebraMap E0 (EJ J) (sigma0 (ellElem k₀)) *
            algebraMap E0 (EJ J) (xE0 - algebraMap ℂ E0 (aSeq k)))) := by
        conv_lhs => rw [hL]
        simp only [map_mul]
        ring
    _ = 1 * algebraMap E0 (EJ J) D_common := by
        rw [hcross, hσcross, one_mul]
        conv_rhs => rw [hR]
        simp only [map_mul]
        ring

private lemma uCocycle_cross {J : Set ℕ} {k₀ k : ℕ} (hk₀ : k₀ ∈ J) (hk : k ∈ J) :
    ((uCocycle hk₀ hk).1 : EJ J) *
      algebraMap E0 (EJ J) (ellElem k₀ * (xE0 - algebraMap ℂ E0 (conjC (aSeq k)))) =
      algebraMap E0 (EJ J) (ellElem k * (xE0 - algebraMap ℂ E0 (conjC (aSeq k₀)))) := by
  have hq1_ell : algebraMap E0 (EJ J) (qNum k₀ k) * ↑(pUnitEJ hk₀)⁻¹ *
      algebraMap E0 (EJ J) (ellElem k₀) = algebraMap E0 (EJ J) (ellElem k) := by
    rw [mul_right_comm, ← map_mul, qNum_mul_ell, map_mul]
    have hp : algebraMap E0 (EJ J) (iota0 (pElem k₀)) = (pUnitEJ hk₀ : EJ J) :=
      (pUnitEJ_val hk₀).symm
    rw [hp, mul_right_comm, Units.mul_inv, one_mul]
  have hu : ((uCocycle hk₀ hk).1 : EJ J) =
      algebraMap E0 (EJ J) (qNum k₀ k) * ↑(pUnitEJ hk₀)⁻¹ *
        (xcaUnitEJ hk₀ : EJ J) * ↑(xcaUnitEJ hk)⁻¹ := by
    simp [uCocycle]
  rw [hu, map_mul, map_mul, ← xcaUnitEJ_val hk, ← xcaUnitEJ_val hk₀]
  calc
    algebraMap E0 (EJ J) (qNum k₀ k) * ↑(pUnitEJ hk₀)⁻¹ *
        (xcaUnitEJ hk₀ : EJ J) * ↑(xcaUnitEJ hk)⁻¹ *
        (algebraMap E0 (EJ J) (ellElem k₀) * (xcaUnitEJ hk : EJ J))
        = (algebraMap E0 (EJ J) (qNum k₀ k) * ↑(pUnitEJ hk₀)⁻¹ *
            algebraMap E0 (EJ J) (ellElem k₀)) * (xcaUnitEJ hk₀ : EJ J) *
          (↑(xcaUnitEJ hk)⁻¹ * (xcaUnitEJ hk : EJ J)) := by ring
    _ = algebraMap E0 (EJ J) (ellElem k) * (xcaUnitEJ hk₀ : EJ J) := by
        rw [hq1_ell, Units.inv_mul, mul_one]

private noncomputable def wNum (k₀ : ℕ) : E0 :=
  xE0 ^ 2 + 1 -
    algebraMap ℂ E0 (2 * Complex.I * ((tSeq k₀ : ℝ) : ℂ)) * yE0 -
    algebraMap ℂ E0 (((tSeq k₀ : ℝ) : ℂ) ^ 2) * xE0

private lemma x_mul_wNum (k₀ : ℕ) : xE0 * wNum k₀ = ellElem k₀ ^ 2 := by
  simp only [wNum, ellElem]
  have hI2 : (algebraMap ℂ E0 (Complex.I * ((tSeq k₀ : ℝ) : ℂ))) ^ 2 =
      -algebraMap ℂ E0 (((tSeq k₀ : ℝ) : ℂ) ^ 2) := by
    rw [← map_pow, mul_pow, Complex.I_sq, neg_one_mul, map_neg]
  calc
    xE0 * (xE0 ^ 2 + 1 - algebraMap ℂ E0 (2 * Complex.I * ↑(tSeq k₀)) * yE0 -
        algebraMap ℂ E0 (↑(tSeq k₀) ^ 2) * xE0)
        = (xE0 ^ 3 + xE0) -
          2 * yE0 * (algebraMap ℂ E0 (Complex.I * ↑(tSeq k₀)) * xE0) -
          algebraMap ℂ E0 (↑(tSeq k₀) ^ 2) * xE0 ^ 2 := by
        simp only [map_mul, map_ofNat]
        ring
    _ = (yE0 - algebraMap ℂ E0 (Complex.I * ↑(tSeq k₀)) * xE0) ^ 2 := by
        rw [← yE0_sq, sub_sq, mul_pow, hI2]
        ring

private lemma wNum_mul_sigma0 (k₀ : ℕ) :
    wNum k₀ * sigma0 (wNum k₀) = iota0 (pElem k₀) ^ 2 := by
  have hx0 : xE0 ≠ 0 := by
    simpa [WeierstrassCurve.Affine.CoordinateRing.XClass, xE0] using
      WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero (W' := wCurve ℂ) 0
  apply mul_left_cancel₀ (pow_ne_zero 2 hx0)
  have hσ : xE0 * sigma0 (wNum k₀) = sigma0 (ellElem k₀) ^ 2 := by
    have := congr_arg sigma0 (x_mul_wNum k₀)
    simpa [map_mul, map_pow, sigma0_xE0] using this
  calc
    xE0 ^ 2 * (wNum k₀ * sigma0 (wNum k₀))
        = (xE0 * wNum k₀) * (xE0 * sigma0 (wNum k₀)) := by ring
    _ = (ellElem k₀ * sigma0 (ellElem k₀)) ^ 2 := by rw [x_mul_wNum, hσ]; ring
    _ = xE0 ^ 2 * iota0 (pElem k₀) ^ 2 := by rw [ellElem_mul_sigma0]; ring

private noncomputable def wCocycle {J : Set ℕ} {k₀ : ℕ} (hk₀ : k₀ ∈ J) :
    normOneSubgrp (sigmaJ J) := by
  let w1 : EJ J := algebraMap E0 (EJ J) (wNum k₀) * (↑(xcaUnitEJ hk₀)⁻¹) ^ 2
  let w2 : EJ J := sigmaJ J w1
  have hw12 : w1 * w2 = 1 := by
    have hσinv : sigmaJ J (↑(xcaUnitEJ hk₀)⁻¹) = ↑(xaUnitEJ hk₀)⁻¹ := by
      apply mul_left_cancel₀ (xaUnitEJ hk₀).ne_zero
      rw [Units.mul_inv]
      have hxa : (xaUnitEJ hk₀ : EJ J) = sigmaJ J (xcaUnitEJ hk₀ : EJ J) := by
        exact (RingEquiv.ext_iff.mp (sigmaJ_invol J) (xaUnitEJ hk₀ : EJ J)).symm
      rw [hxa, ← map_mul, Units.mul_inv, map_one]
    dsimp [w2, w1]
    rw [map_mul, sigmaJ_map_E0, map_pow, hσinv]
    calc
      algebraMap E0 (EJ J) (wNum k₀) * (↑(xcaUnitEJ hk₀)⁻¹) ^ 2 *
          (algebraMap E0 (EJ J) (sigma0 (wNum k₀)) * (↑(xaUnitEJ hk₀)⁻¹) ^ 2)
          = algebraMap E0 (EJ J) (wNum k₀ * sigma0 (wNum k₀)) *
            (↑(xaUnitEJ hk₀)⁻¹ * ↑(xcaUnitEJ hk₀)⁻¹) ^ 2 := by
          rw [map_mul]
          ring
      _ = ((xaUnitEJ hk₀ : EJ J) * (xcaUnitEJ hk₀ : EJ J) *
            (↑(xaUnitEJ hk₀)⁻¹ * ↑(xcaUnitEJ hk₀)⁻¹)) ^ 2 := by
          rw [wNum_mul_sigma0, map_pow, iota0_pElem_factor, map_mul, ← xcaUnitEJ_val hk₀]
          change ((xaUnitEJ hk₀ : EJ J) * (xcaUnitEJ hk₀ : EJ J)) ^ 2 * _ = _
          ring
      _ = 1 := by
          have : (xaUnitEJ hk₀ : EJ J) * (xcaUnitEJ hk₀ : EJ J) *
              (↑(xaUnitEJ hk₀)⁻¹ * ↑(xcaUnitEJ hk₀)⁻¹) =
              ((xaUnitEJ hk₀ : EJ J) * ↑(xaUnitEJ hk₀)⁻¹) *
                ((xcaUnitEJ hk₀ : EJ J) * ↑(xcaUnitEJ hk₀)⁻¹) := by ring
          rw [this, Units.mul_inv, Units.mul_inv, one_mul, one_pow]
  let wU : (EJ J)ˣ := ⟨w1, w2, hw12, mul_comm w1 w2 ▸ hw12⟩
  refine ⟨wU, ?_⟩
  rw [mem_normOneSubgrp]
  ext
  exact hw12

private lemma wCocycle_cross {J : Set ℕ} {k₀ : ℕ} (hk₀ : k₀ ∈ J) :
    ((wCocycle hk₀).1 : EJ J) *
      algebraMap E0 (EJ J) (xE0 * (xE0 - algebraMap ℂ E0 (conjC (aSeq k₀))) ^ 2) =
      algebraMap E0 (EJ J) (ellElem k₀ ^ 2) := by
  have hw : ((wCocycle hk₀).1 : EJ J) =
      algebraMap E0 (EJ J) (wNum k₀) * (↑(xcaUnitEJ hk₀)⁻¹) ^ 2 := rfl
  rw [hw, map_mul, map_pow, ← xcaUnitEJ_val hk₀, ← x_mul_wNum, map_mul]
  calc
    algebraMap E0 (EJ J) (wNum k₀) * (↑(xcaUnitEJ hk₀)⁻¹) ^ 2 *
        (algebraMap E0 (EJ J) xE0 * (xcaUnitEJ hk₀ : EJ J) ^ 2)
        = algebraMap E0 (EJ J) xE0 * algebraMap E0 (EJ J) (wNum k₀) *
          (↑(xcaUnitEJ hk₀)⁻¹ * (xcaUnitEJ hk₀ : EJ J)) ^ 2 := by ring
    _ = algebraMap E0 (EJ J) xE0 * algebraMap E0 (EJ J) (wNum k₀) := by
        rw [Units.inv_mul, one_pow, mul_one]

/-! #### Exact isomorphism `UnitCohom (EJ J) ≃* Multiplicative (J →₀ ZMod 2)` -/

private lemma unit_EJ_repr {J : Set ℕ} (v : (EJ J)ˣ) :
    ∃ (g : E0) (s₁ s₂ : D0), g ≠ 0 ∧ s₁ ∈ sMon J ∧ s₂ ∈ sMon J ∧
      (v : EJ J) * algebraMap E0 (EJ J) (iota0 s₁) = algebraMap E0 (EJ J) g ∧
      g ∣ iota0 (s₁ * s₂) := by
  rcases IsLocalization.surj (sMonE J) (v : EJ J) with ⟨⟨g, ⟨_, s₁, hs₁, rfl⟩⟩, hg⟩
  rcases IsLocalization.surj (sMonE J) (↑v⁻¹ : EJ J) with ⟨⟨h, ⟨_, s₂, hs₂, rfl⟩⟩, hh⟩
  have hprod : g * h = iota0 (s₁ * s₂) := by
    apply IsLocalization.injective (EJ J) (sMonE_le_nzd J)
    rw [map_mul, ← hg, ← hh, map_mul]
    calc
      (v : EJ J) * algebraMap E0 (EJ J) (iota0 s₁) *
          ((↑v⁻¹ : EJ J) * algebraMap E0 (EJ J) (iota0 s₂))
          = ((v : EJ J) * (↑v⁻¹ : EJ J)) *
            (algebraMap E0 (EJ J) (iota0 s₁) * algebraMap E0 (EJ J) (iota0 s₂)) := by ring
      _ = _ := by rw [Units.mul_inv, one_mul, ← map_mul]
  have hs12 : iota0 (s₁ * s₂) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp (sMonE_le_nzd J ⟨s₁ * s₂, Submonoid.mul_mem _ hs₁ hs₂, rfl⟩)
  have hg0 : g ≠ 0 := fun h0 => hs12 (by simp [← hprod, h0])
  exact ⟨g, s₁, s₂, hg0, hs₁, hs₂, hg, ⟨h, hprod.symm⟩⟩

private lemma const_norm_one_mem_coboundary (J : Set ℕ) {c : ℂ} (hc : c * conjC c = 1) :
    ∃ cu : normOneSubgrp (sigmaJ J),
      (cu.1 : EJ J) = algebraMap E0 (EJ J) (algebraMap ℂ E0 c) ∧
      cu ∈ coboundarySubgrp (sigmaJ J) (sigmaJ_invol J) := by
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
  let cU : (EJ J)ˣ :=
    ⟨algebraMap E0 (EJ J) (algebraMap ℂ E0 c),
     algebraMap E0 (EJ J) (algebraMap ℂ E0 c⁻¹),
     by rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one],
     by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one]⟩
  have hmem : cU ∈ normOneSubgrp (sigmaJ J) := by
    rw [mem_normOneSubgrp]
    ext
    change algebraMap E0 (EJ J) (algebraMap ℂ E0 c) *
      sigmaJ J (algebraMap E0 (EJ J) (algebraMap ℂ E0 c)) = 1
    rw [sigmaJ_map_E0, sigma0_algC, ← map_mul, ← map_mul, hc, map_one, map_one]
  refine ⟨⟨cU, hmem⟩, rfl, ?_⟩
  by_cases hneg : c = -1
  · rcases neg_one_mem_coboundary (sigmaJ J) (sigmaJ_invol J) (jEJ_sq J) (sigmaJ_jEJ J) with
      ⟨_, _, hcb⟩
    have heq : (⟨cU, hmem⟩ : normOneSubgrp (sigmaJ J)) = ⟨-1, by ext; simp⟩ := by
      ext
      change algebraMap E0 (EJ J) (algebraMap ℂ E0 c) = -1
      simp [hneg]
    exact heq ▸ hcb
  · let z : ℂ := 1 + conjC c
    have hz0 : z ≠ 0 := by
      intro h0
      apply hneg
      have := congr_arg conjC h0
      simp only [z, map_add, map_one, Complex.conj_conj, map_zero] at this
      linear_combination this
    let zU : (EJ J)ˣ :=
      ⟨algebraMap E0 (EJ J) (algebraMap ℂ E0 z),
       algebraMap E0 (EJ J) (algebraMap ℂ E0 z⁻¹),
       by rw [← map_mul, ← map_mul, mul_inv_cancel₀ hz0, map_one, map_one],
       by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hz0, map_one, map_one]⟩
    refine ⟨zU, Subtype.ext ?_⟩
    ext
    change sigmaJ J (algebraMap E0 (EJ J) (algebraMap ℂ E0 z)) *
      algebraMap E0 (EJ J) (algebraMap ℂ E0 z⁻¹) =
      algebraMap E0 (EJ J) (algebraMap ℂ E0 c)
    rw [sigmaJ_map_E0, sigma0_algC, ← map_mul, ← map_mul]
    congr 2
    rw [mul_inv_eq_iff_eq_mul₀ hz0]
    simp only [z, map_add, map_one, Complex.conj_conj]
    rw [mul_add, mul_one, hc, add_comm]

private lemma zmod2_pow_add {G : Type*} [Group G] {g : G} (hg : g * g = 1) (a b : ZMod 2) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  have hval : ∀ x : ZMod 2, x.val = 0 ∨ x.val = 1 := fun x => by
    have := ZMod.val_lt x
    omega
  have hadd : (a + b).val = (a.val + b.val) % 2 := ZMod.val_add a b
  rw [hadd]
  rcases hval a with ha | ha <;> rcases hval b with hb | hb <;>
    simp [ha, hb, hg]

private noncomputable def netValJ (J : Set ℕ) (k : ℕ) (s : Fin 4) (w : (EJ J)ˣ) : ℤ :=
  let rep := unit_EJ_repr w
  let gw := Classical.choose rep
  let sw := Classical.choose (Classical.choose_spec rep)
  (nfCount (prSlot k s) (Ideal.span ({gw} : Set E0)) : ℤ) -
    (nfCount (prSlot k s) (Ideal.span ({iota0 sw} : Set E0)) : ℤ)

private lemma netValJ_spec (J : Set ℕ) (k : ℕ) (s : Fin 4) (w : (EJ J)ˣ) (a b : E0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hwab : (w : EJ J) * algebraMap E0 (EJ J) b = algebraMap E0 (EJ J) a) :
    netValJ J k s w =
      (nfCount (prSlot k s) (Ideal.span ({a} : Set E0)) : ℤ) -
        (nfCount (prSlot k s) (Ideal.span ({b} : Set E0)) : ℤ) := by
  let rep := unit_EJ_repr w
  let gw := Classical.choose rep
  let sw := Classical.choose (Classical.choose_spec rep)
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec rep))
  have hcross : gw * b = a * iota0 sw := by
    apply IsLocalization.injective (EJ J) (sMonE_le_nzd J)
    have hgw : (w : EJ J) * algebraMap E0 (EJ J) (iota0 sw) = algebraMap E0 (EJ J) gw :=
      hsp.2.2.2.1
    rw [map_mul, map_mul, ← hgw, ← hwab]
    ring
  have hgwI : Ideal.span ({gw} : Set E0) ≠ ⊥ := span_ne_bot hsp.1
  have hswI : Ideal.span ({iota0 sw} : Set E0) ≠ ⊥ :=
    span_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp
      (sMonE_le_nzd J (Submonoid.mem_map.mpr ⟨sw, hsp.2.1, rfl⟩)))
  have hc := congr_arg (fun x : E0 => nfCount (prSlot k s) (Ideal.span ({x} : Set E0))) hcross
  simp only [← Ideal.span_singleton_mul_span_singleton] at hc
  rw [nfCount_mul _ hgwI (span_ne_bot hb), nfCount_mul _ (span_ne_bot ha) hswI] at hc
  change (nfCount (prSlot k s) (Ideal.span ({gw} : Set E0)) : ℤ) -
    (nfCount (prSlot k s) (Ideal.span ({iota0 sw} : Set E0)) : ℤ) = _
  omega

private lemma netValJ_one (J : Set ℕ) (k : ℕ) (s : Fin 4) : netValJ J k s 1 = 0 := by
  rw [netValJ_spec J k s 1 1 1 one_ne_zero one_ne_zero (by simp), sub_self]

private lemma netValJ_mul (J : Set ℕ) (k : ℕ) (s : Fin 4) (w₁ w₂ : (EJ J)ˣ) :
    netValJ J k s (w₁ * w₂) = netValJ J k s w₁ + netValJ J k s w₂ := by
  rcases unit_EJ_repr w₁ with ⟨g₁, s₁, _, hg₁, hs₁, _, hu₁, _⟩
  rcases unit_EJ_repr w₂ with ⟨g₂, s₂, _, hg₂, hs₂, _, hu₂, _⟩
  have hs₁0 : iota0 s₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp
    (sMonE_le_nzd J (Submonoid.mem_map.mpr ⟨s₁, hs₁, rfl⟩))
  have hs₂0 : iota0 s₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp
    (sMonE_le_nzd J (Submonoid.mem_map.mpr ⟨s₂, hs₂, rfl⟩))
  have hu12 : ((w₁ * w₂ : (EJ J)ˣ) : EJ J) * algebraMap E0 (EJ J) (iota0 s₁ * iota0 s₂) =
      algebraMap E0 (EJ J) (g₁ * g₂) := by
    rw [Units.val_mul, map_mul, map_mul, ← hu₁, ← hu₂]
    ring
  rw [netValJ_spec J k s w₁ g₁ (iota0 s₁) hg₁ hs₁0 hu₁,
    netValJ_spec J k s w₂ g₂ (iota0 s₂) hg₂ hs₂0 hu₂,
    netValJ_spec J k s (w₁ * w₂) (g₁ * g₂) (iota0 s₁ * iota0 s₂)
      (mul_ne_zero hg₁ hg₂) (mul_ne_zero hs₁0 hs₂0) hu12,
    ← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_mul_span_singleton,
    nfCount_mul _ (span_ne_bot hg₁) (span_ne_bot hg₂),
    nfCount_mul _ (span_ne_bot hs₁0) (span_ne_bot hs₂0)]
  omega

private noncomputable def netValJHom (J : Set ℕ) (k : ℕ) (s : Fin 4) :
    (EJ J)ˣ →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (netValJ J k s w)
  map_one' := by rw [netValJ_one, ofAdd_zero]
  map_mul' w₁ w₂ := by rw [netValJ_mul, ofAdd_add]

private lemma netValJ_inv (J : Set ℕ) (k : ℕ) (s : Fin 4) (w : (EJ J)ˣ) :
    netValJ J k s w⁻¹ = -netValJ J k s w :=
  Multiplicative.ofAdd.injective (map_inv (netValJHom J k s) w)

private lemma netValJ_zpow (J : Set ℕ) (k : ℕ) (s : Fin 4) (w : (EJ J)ˣ) (z : ℤ) :
    netValJ J k s (w ^ z) = z * netValJ J k s w := by
  have hz := congr_arg Multiplicative.toAdd (map_zpow (netValJHom J k s) w z)
  simpa [netValJHom, zsmul_eq_mul] using hz

private lemma netValJ_prod (J : Set ℕ) (k : ℕ) (s : Fin 4) (S : Finset J) (fn : J → (EJ J)ˣ) :
    netValJ J k s (∏ i ∈ S, fn i) = ∑ i ∈ S, netValJ J k s (fn i) :=
  Finset.induction_on S (by simp [netValJ_one]) fun a S' ha ih => by
    rw [Finset.prod_insert ha, Finset.sum_insert ha, netValJ_mul, ih]

private noncomputable def cohomEquivFinsupp (J : Set ℕ) :
    UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J) ≃*
      Multiplicative (J →₀ ZMod 2) := by
  by_cases hJ : J.Nonempty
  · let k₀ : ℕ := Classical.choose hJ
    have hk₀ : k₀ ∈ J := Classical.choose_spec hJ
    let gen : J → UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J) := fun i =>
      if i.1 = k₀ then QuotientGroup.mk (wCocycle hk₀)
      else QuotientGroup.mk (uCocycle hk₀ i.2)
    let φ : Multiplicative (J →₀ ZMod 2) →* UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J) :=
      { toFun := fun f => f.toAdd.prod fun i a => gen i ^ a.val
        map_one' := Finsupp.prod_zero_index
        map_mul' := fun f₁ f₂ => by
          change (f₁.toAdd + f₂.toAdd).prod (fun i a => gen i ^ a.val) = _
          exact Finsupp.prod_add_index' (fun _ => pow_zero _)
            (fun i a b => zmod2_pow_add
              (unitCohom_sq_eq_one (sigmaJ J) (sigmaJ_invol J) (gen i)) a b) }
    refine (MulEquiv.ofBijective φ ⟨?_, ?_⟩).symm
    · -- Injectivity of φ
      refine (MonoidHom.ker_eq_bot_iff φ).mp (eq_bot_iff.mpr fun fm hfm => ?_)
      let f : J →₀ ZMod 2 := fm.toAdd
      let ε₀ : ℕ := (f ⟨k₀, hk₀⟩).val
      have hε₀ : ε₀ = 0 ∨ ε₀ = 1 := by
        have := ZMod.val_lt (f ⟨k₀, hk₀⟩)
        omega
      let T : Finset J := f.support.filter fun i => i.1 ≠ k₀
      have hT_one : ∀ i ∈ T, (f i).val = 1 := by
        intro i hi
        have hne : f i ≠ 0 := (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hi).1)
        have hlt := ZMod.val_lt (f i)
        have hv0 : (f i).val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero (f i)).mp h0)
        omega
      have hφ_eq : φ fm =
          QuotientGroup.mk (wCocycle hk₀ ^ ε₀ * ∏ i ∈ T, uCocycle hk₀ i.2) := by
        change (∏ i ∈ f.support, gen i ^ (f i).val) =
          QuotientGroup.mk' (coboundarySubgrp (sigmaJ J) (sigmaJ_invol J))
            (wCocycle hk₀ ^ ε₀ * ∏ i ∈ T, uCocycle hk₀ i.2)
        rw [map_mul, map_pow, map_prod]
        simp only [QuotientGroup.mk'_apply]
        by_cases hk0s : (⟨k₀, hk₀⟩ : J) ∈ f.support
        · have hsplit : f.support = insert ⟨k₀, hk₀⟩ T := by
            ext i
            simp only [T, Finset.mem_insert, Finset.mem_filter]
            constructor
            · intro hi
              by_cases hik : i.1 = k₀
              · left; exact Subtype.ext hik
              · exact Or.inr ⟨hi, hik⟩
            · rintro (rfl | ⟨hi, _⟩)
              · exact hk0s
              · exact hi
          have hnot : (⟨k₀, hk₀⟩ : J) ∉ T := by simp [T]
          rw [hsplit, Finset.prod_insert hnot]
          congr 1
          · simp [gen, ε₀]
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hik : i.1 ≠ k₀ := (Finset.mem_filter.mp hi).2
            simp [gen, hik, hT_one i hi]
        · have hε₀0 : ε₀ = 0 := by
            have hf0 : f ⟨k₀, hk₀⟩ = 0 := Finsupp.notMem_support_iff.mp hk0s
            simp [ε₀, hf0]
          have hTeq : f.support = T := by
            ext i
            simp only [T, Finset.mem_filter]
            exact ⟨fun hi => ⟨hi, fun hik => by
              have he : i = ⟨k₀, hk₀⟩ := Subtype.ext hik; exact hk0s (he ▸ hi)⟩, fun h => h.1⟩
          rw [hε₀0, pow_zero, one_mul, hTeq]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hik : i.1 ≠ k₀ := (Finset.mem_filter.mp hi).2
          simp [gen, hik, hT_one i hi]
      rw [MonoidHom.mem_ker, hφ_eq, (QuotientGroup.eq_one_iff _)] at hfm
      rcases hfm with ⟨v, hv⟩
      have hveq : sigmaJ J (v : EJ J) =
          (((wCocycle hk₀).1 : EJ J) ^ ε₀ *
            ∏ i ∈ T, ((uCocycle hk₀ i.2).1 : EJ J)) * (v : EJ J) := by
        have h1 : sigmaJ J (v : EJ J) * (↑v⁻¹ : EJ J) =
            ((wCocycle hk₀).1 : EJ J) ^ ε₀ *
              ∏ i ∈ T, ((uCocycle hk₀ i.2).1 : EJ J) := by
          have := congr_arg (fun w : normOneSubgrp (sigmaJ J) => (w.1 : EJ J)) hv
          simpa [coboundaryHom] using this
        rw [← h1, mul_assoc, Units.inv_mul, mul_one]
      rcases unit_EJ_repr v with ⟨g, s₁, s₂, hg0, hs₁, hs₂, hvg, hgdvd⟩
      have hσvg : sigmaJ J (v : EJ J) * algebraMap E0 (EJ J) (iota0 s₁) =
          algebraMap E0 (EJ J) (sigma0 g) := by
        have := congr_arg (sigmaJ J) hvg
        simpa [map_mul, sigmaJ_map_E0, sigma0_iota0] using this
      let wDen : E0 := (xE0 * (xE0 - algebraMap ℂ E0 (conjC (aSeq k₀))) ^ 2) ^ ε₀
      let wTop : E0 := (ellElem k₀ ^ 2) ^ ε₀
      let uDen : E0 := ∏ i ∈ T, (ellElem k₀ * (xE0 - algebraMap ℂ E0 (conjC (aSeq i.1))))
      let uTop : E0 := ∏ i ∈ T, (ellElem i.1 * (xE0 - algebraMap ℂ E0 (conjC (aSeq k₀))))
      have hpoly_eq : wTop * uTop * g = wDen * uDen * sigma0 g := by
        apply IsLocalization.injective (EJ J) (sMonE_le_nzd J)
        have hw_c : ((wCocycle hk₀).1 : EJ J) ^ ε₀ * algebraMap E0 (EJ J) wDen =
            algebraMap E0 (EJ J) wTop := by
          dsimp [wDen, wTop]
          rw [map_pow, map_pow, ← mul_pow, wCocycle_cross]
        have hu_c : (∏ i ∈ T, ((uCocycle hk₀ i.2).1 : EJ J)) * algebraMap E0 (EJ J) uDen =
            algebraMap E0 (EJ J) uTop := by
          dsimp [uDen, uTop]
          rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => uCocycle_cross hk₀ i.2
        simp only [map_mul]
        rw [← hw_c, ← hu_c, ← hvg, ← hσvg]
        calc
          ((wCocycle hk₀).1 : EJ J) ^ ε₀ * algebraMap E0 (EJ J) wDen *
              ((∏ i ∈ T, ((uCocycle hk₀ i.2).1 : EJ J)) * algebraMap E0 (EJ J) uDen) *
              ((v : EJ J) * algebraMap E0 (EJ J) (iota0 s₁))
              = algebraMap E0 (EJ J) wDen * algebraMap E0 (EJ J) uDen *
                ((((wCocycle hk₀).1 : EJ J) ^ ε₀ *
                  ∏ i ∈ T, ((uCocycle hk₀ i.2).1 : EJ J)) * (v : EJ J) *
                  algebraMap E0 (EJ J) (iota0 s₁)) := by ring
          _ = algebraMap E0 (EJ J) wDen * algebraMap E0 (EJ J) uDen *
                (sigmaJ J (v : EJ J) * algebraMap E0 (EJ J) (iota0 s₁)) := by rw [← hveq]
      have hx0 : xE0 ≠ 0 := by
        simpa [WeierstrassCurve.Affine.CoordinateRing.XClass, xE0] using
          WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero (W' := wCurve ℂ) 0
      have hxca0 : ∀ m : ℕ, xE0 - algebraMap ℂ E0 (conjC (aSeq m)) ≠ 0 := fun m h0 => by
        apply WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero
          (W' := wCurve ℂ) (conjC (aSeq m))
        rw [WeierstrassCurve.Affine.CoordinateRing.XClass, map_sub]
        exact h0
      have hwTopI : Ideal.span ({wTop} : Set E0) ≠ ⊥ :=
        span_ne_bot (pow_ne_zero _ (pow_ne_zero 2 (ellElem_ne_zero k₀)))
      have huTopI : Ideal.span ({uTop} : Set E0) ≠ ⊥ :=
        span_ne_bot (Finset.prod_ne_zero_iff.mpr fun i _ =>
          mul_ne_zero (ellElem_ne_zero i.1) (hxca0 k₀))
      have hwDenI : Ideal.span ({wDen} : Set E0) ≠ ⊥ :=
        span_ne_bot
          (pow_ne_zero _ (mul_ne_zero hx0 (pow_ne_zero 2 (hxca0 k₀))))
      have huDenI : Ideal.span ({uDen} : Set E0) ≠ ⊥ :=
        span_ne_bot (Finset.prod_ne_zero_iff.mpr fun i _ =>
          mul_ne_zero (ellElem_ne_zero k₀) (hxca0 i.1))
      have hgI : Ideal.span ({g} : Set E0) ≠ ⊥ := span_ne_bot hg0
      have hσgI : Ideal.span ({sigma0 g} : Set E0) ≠ ⊥ :=
        span_ne_bot fun h => hg0 (sigma0.injective (by simpa using h))
      have hcnt_ell_P : ∀ m l,
          nfCount (prP m) (Ideal.span ({ellElem l} : Set E0)) = if m = l then 1 else 0 := by
        intro m l
        rw [span_ellElem]
        change nfCount (prSlot m 0) ((prT * prSlot l 0) * prSlot l 3) = _
        rw [nfCount_mul _ (mul_ne_zero prT_ne_bot (prSlot_ne_bot l 0))
            (prSlot_ne_bot l 3), nfCount_mul _ prT_ne_bot (prSlot_ne_bot l 0)]
        have h03 : prSlot m 0 ≠ prSlot l 3 := fun h =>
          absurd (congr_arg Fin.val (Prod.mk.inj (@prSlot_injective (m, 0) (l, 3) h)).2)
            (by norm_num)
        have hiff : (prSlot m 0 = prSlot l 0) ↔ m = l :=
          ⟨fun h => (Prod.mk.inj (@prSlot_injective (m, 0) (l, 0) h)).1,
           fun h => by rw [h]⟩
        rw [nfCount_prime_eq (prSlot_prime m 0) prT_prime, if_neg (prSlot_ne_prT m 0),
          nfCount_prime_eq (prSlot_prime m 0) (prSlot_prime l 0),
          nfCount_prime_eq (prSlot_prime m 0) (prSlot_prime l 3),
          if_neg h03, zero_add, add_zero]
        simp only [hiff]
      have hcnt_ell_Pm : ∀ m l, nfCount (prPm m) (Ideal.span ({ellElem l} : Set E0)) = 0 := by
        intro m l
        rw [span_ellElem]
        change nfCount (prSlot m 1) ((prT * prSlot l 0) * prSlot l 3) = 0
        rw [nfCount_mul _ (mul_ne_zero prT_ne_bot (prSlot_ne_bot l 0))
            (prSlot_ne_bot l 3), nfCount_mul _ prT_ne_bot (prSlot_ne_bot l 0)]
        rw [nfCount_prime_eq (prSlot_prime m 1) prT_prime, if_neg (prSlot_ne_prT m 1),
          nfCount_prime_eq (prSlot_prime m 1) (prSlot_prime l 0),
          if_neg (fun h => by
            have := (Prod.mk.inj (@prSlot_injective (m, 1) (l, 0) h)).2
            exact absurd (congr_arg Fin.val this) (by norm_num)),
          nfCount_prime_eq (prSlot_prime m 1) (prSlot_prime l 3),
          if_neg (fun h => by
            have := (Prod.mk.inj (@prSlot_injective (m, 1) (l, 3) h)).2
            exact absurd (congr_arg Fin.val this) (by norm_num))]
      have hcnt_xca_01 : ∀ m l (s : Fin 4), (s = 0 ∨ s = 1) →
          nfCount (prSlot m s) (Ideal.span ({xE0 - algebraMap ℂ E0 (conjC (aSeq l))} : Set E0)) =
            0 := by
        intro m l s hs
        rw [span_x_sub_ca]
        change nfCount (prSlot m s) (prSlot l 2 * prSlot l 3) = 0
        rw [nfCount_mul _ (prSlot_ne_bot l 2) (prSlot_ne_bot l 3)]
        rw [nfCount_prime_eq (prSlot_prime m s) (prSlot_prime l 2),
          nfCount_prime_eq (prSlot_prime m s) (prSlot_prime l 3)]
        have h2 : prSlot m s ≠ prSlot l 2 := fun h => by
          have := congr_arg Fin.val (Prod.mk.inj (@prSlot_injective (m, s) (l, 2) h)).2
          rcases hs with rfl | rfl <;> norm_num at this
        have h3 : prSlot m s ≠ prSlot l 3 := fun h => by
          have := congr_arg Fin.val (Prod.mk.inj (@prSlot_injective (m, s) (l, 3) h)).2
          rcases hs with rfl | rfl <;> norm_num at this
        rw [if_neg h2, if_neg h3]
      have hcnt_x_01 : ∀ m (s : Fin 4),
          nfCount (prSlot m s) (Ideal.span ({xE0} : Set E0)) = 0 := by
        intro m s
        rw [span_xE0, nfCount_mul _ prT_ne_bot prT_ne_bot,
          nfCount_prime_eq (prSlot_prime m s) prT_prime, if_neg (prSlot_ne_prT m s)]
      have hspan_prod : ∀ (S : Finset J) (fn : J → E0),
          Ideal.span ({∏ i ∈ S, fn i} : Set E0) =
            ∏ i ∈ S, Ideal.span ({fn i} : Set E0) := by
        intro S fn
        refine Finset.induction_on S (by simp [Ideal.one_eq_top]) fun a S' ha ih => by
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            ← Ideal.span_singleton_mul_span_singleton, ih]
      have hideal_eq : Ideal.span ({wTop} : Set E0) * Ideal.span ({uTop} : Set E0) *
          Ideal.span ({g} : Set E0) =
          Ideal.span ({wDen} : Set E0) * Ideal.span ({uDen} : Set E0) *
            Ideal.span ({sigma0 g} : Set E0) := by
        simp only [Ideal.span_singleton_mul_span_singleton, hpoly_eq]
      let Ig := Ideal.span ({g} : Set E0)
      -- Compare prPm m for all m:
      have hPm_eq : ∀ m : ℕ, nfCount (prPm m) Ig = nfCount (prPbm m) Ig := by
        intro m
        have hc := congr_arg (nfCount (prPm m)) hideal_eq
        rw [nfCount_mul _ (mul_ne_zero hwTopI huTopI) hgI, nfCount_mul _ hwTopI huTopI,
          nfCount_mul _ (mul_ne_zero hwDenI huDenI) hσgI, nfCount_mul _ hwDenI huDenI] at hc
        have h1 : nfCount (prPm m) (Ideal.span ({wTop} : Set E0)) = 0 := by
          simp [wTop, ← Ideal.span_singleton_pow, nfCount_pow, hcnt_ell_Pm]
        have h2 : nfCount (prPm m) (Ideal.span ({uTop} : Set E0)) = 0 := by
          dsimp [uTop]
          rw [hspan_prod, nfCount_finset_prod _ _ _ (fun i _ =>
            span_ne_bot (mul_ne_zero (ellElem_ne_zero i.1) (hxca0 k₀)))]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Ideal.span_singleton_mul_span_singleton,
            nfCount_mul _ (span_ne_bot (ellElem_ne_zero i.1))
              (span_ne_bot (hxca0 k₀)),
            hcnt_ell_Pm,
            show nfCount (prPm m) _ = 0 from hcnt_xca_01 m k₀ 1 (Or.inr rfl), add_zero]
        have h3 : nfCount (prPm m) (Ideal.span ({wDen} : Set E0)) = 0 := by
          dsimp [wDen]
          rw [← Ideal.span_singleton_pow, nfCount_pow,
            ← Ideal.span_singleton_mul_span_singleton,
            nfCount_mul _ (span_ne_bot hx0)
              (span_ne_bot (pow_ne_zero 2 (hxca0 k₀))),
            ← Ideal.span_singleton_pow, nfCount_pow,
            show nfCount (prPm m) (Ideal.span ({xE0} : Set E0)) = 0 from hcnt_x_01 m 1,
            show nfCount (prPm m) (Ideal.span ({xE0 - algebraMap ℂ E0 (conjC (aSeq k₀))} : Set E0))
              = 0 from hcnt_xca_01 m k₀ 1 (Or.inr rfl)]
          simp
        have h4 : nfCount (prPm m) (Ideal.span ({uDen} : Set E0)) = 0 := by
          dsimp [uDen]
          rw [hspan_prod, nfCount_finset_prod _ _ _ (fun i _ =>
            span_ne_bot (mul_ne_zero (ellElem_ne_zero k₀) (hxca0 i.1)))]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Ideal.span_singleton_mul_span_singleton,
            nfCount_mul _ (span_ne_bot (ellElem_ne_zero k₀))
              (span_ne_bot (hxca0 i.1)),
            hcnt_ell_Pm,
            show nfCount (prPm m) _ = 0 from hcnt_xca_01 m i.1 1 (Or.inr rfl), add_zero]
        have h5 : nfCount (prPm m) (Ideal.span ({sigma0 g} : Set E0)) = nfCount (prPbm m) Ig :=
          nfCount_sigma0 m 1 hg0
        rw [h1, h2, h3, h4, h5] at hc
        simpa [Ig] using hc
      -- Compare prP m for all m:
      have hP_eq : ∀ m : ℕ,
          (if m = k₀ then 2 * ε₀ else 0) + (T.filter fun i => m = i.1).card +
            nfCount (prP m) Ig =
          (if m = k₀ then T.card else 0) + nfCount (prPb m) Ig := by
        intro m
        have hc := congr_arg (nfCount (prP m)) hideal_eq
        rw [nfCount_mul _ (mul_ne_zero hwTopI huTopI) hgI, nfCount_mul _ hwTopI huTopI,
          nfCount_mul _ (mul_ne_zero hwDenI huDenI) hσgI, nfCount_mul _ hwDenI huDenI] at hc
        have h1 : nfCount (prP m) (Ideal.span ({wTop} : Set E0)) =
            if m = k₀ then 2 * ε₀ else 0 := by
          simp only [wTop, ← Ideal.span_singleton_pow, nfCount_pow, hcnt_ell_P]
          split_ifs <;> ring
        have h2 : nfCount (prP m) (Ideal.span ({uTop} : Set E0)) =
            (T.filter fun i => m = i.1).card := by
          dsimp [uTop]
          rw [hspan_prod, nfCount_finset_prod _ _ _ (fun i _ =>
            span_ne_bot (mul_ne_zero (ellElem_ne_zero i.1) (hxca0 k₀)))]
          have : ∀ i ∈ T, nfCount (prP m)
              (Ideal.span ({ellElem i.1 * (xE0 - algebraMap ℂ E0 (conjC (aSeq k₀)))} : Set E0)) =
              if m = i.1 then 1 else 0 := by
            intro i _
            rw [← Ideal.span_singleton_mul_span_singleton,
              nfCount_mul _ (span_ne_bot (ellElem_ne_zero i.1))
                (span_ne_bot (hxca0 k₀)),
              hcnt_ell_P,
            show nfCount (prP m) _ = 0 from hcnt_xca_01 m k₀ 0 (Or.inl rfl), add_zero]
          rw [Finset.sum_congr rfl this, Finset.card_filter]
        have h3 : nfCount (prP m) (Ideal.span ({wDen} : Set E0)) = 0 := by
          dsimp [wDen]
          rw [← Ideal.span_singleton_pow, nfCount_pow,
            ← Ideal.span_singleton_mul_span_singleton,
            nfCount_mul _ (span_ne_bot hx0)
              (span_ne_bot (pow_ne_zero 2 (hxca0 k₀))),
            ← Ideal.span_singleton_pow, nfCount_pow,
            show nfCount (prP m) (Ideal.span ({xE0} : Set E0)) = 0 from hcnt_x_01 m 0,
            show nfCount (prP m) (Ideal.span ({xE0 - algebraMap ℂ E0 (conjC (aSeq k₀))} : Set E0))
              = 0 from hcnt_xca_01 m k₀ 0 (Or.inl rfl)]
          simp
        have h4 : nfCount (prP m) (Ideal.span ({uDen} : Set E0)) =
            if m = k₀ then T.card else 0 := by
          dsimp [uDen]
          rw [hspan_prod, nfCount_finset_prod _ _ _ (fun i _ =>
            span_ne_bot (mul_ne_zero (ellElem_ne_zero k₀) (hxca0 i.1)))]
          have : ∀ i ∈ T, nfCount (prP m)
              (Ideal.span ({ellElem k₀ * (xE0 - algebraMap ℂ E0 (conjC (aSeq i.1)))} : Set E0)) =
              if m = k₀ then 1 else 0 := by
            intro i _
            rw [← Ideal.span_singleton_mul_span_singleton,
              nfCount_mul _ (span_ne_bot (ellElem_ne_zero k₀))
                (span_ne_bot (hxca0 i.1)),
              hcnt_ell_P,
            show nfCount (prP m) _ = 0 from hcnt_xca_01 m i.1 0 (Or.inl rfl), add_zero]
          rw [Finset.sum_congr rfl this]
          split_ifs <;> simp
        have h5 : nfCount (prP m) (Ideal.span ({sigma0 g} : Set E0)) = nfCount (prPb m) Ig :=
          nfCount_sigma0 m 0 hg0
        rw [h1, h2, h3, h4, h5, zero_add] at hc
        exact hc
      -- Factor support of Ig:
      rcases sMon_factors J (Submonoid.mul_mem _ hs₁ hs₂) with ⟨Ks, _, hsup_s, _⟩
      let K : Finset ℕ := insert k₀ (Ks ∪ T.image Subtype.val)
      have hsup_g : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors Ig,
          ∃ k ∈ K, ∃ idx : Fin 4, P = prSlot k idx := by
        intro P hP
        have hdvdI : Ig ∣ Ideal.span ({iota0 (s₁ * s₂)} : Set E0) := by
          rcases hgdvd with ⟨h, hh⟩
          exact ⟨Ideal.span {h}, by rw [Ideal.span_singleton_mul_span_singleton, hh]⟩
        have hIs : Ideal.span ({iota0 (s₁ * s₂)} : Set E0) ≠ ⊥ :=
          span_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp
            (sMonE_le_nzd J ⟨s₁ * s₂, Submonoid.mul_mem _ hs₁ hs₂, rfl⟩))
        have hPs : P ∈ UniqueFactorizationMonoid.normalizedFactors
            (Ideal.span ({iota0 (s₁ * s₂)} : Set E0)) := by
          rcases hdvdI with ⟨C, hC⟩
          have hC0 : C ≠ ⊥ := fun h0 => hIs (by rw [hC, h0, Ideal.mul_bot])
          rw [hC, UniqueFactorizationMonoid.normalizedFactors_mul hgI hC0]
          exact Multiset.mem_add.mpr (Or.inl hP)
        rcases hsup_s P hPs with ⟨k, hk, idx, rfl⟩
        exact ⟨k, Finset.mem_insert_of_mem (Finset.mem_union_left _ hk), idx, rfl⟩
      rcases principal_prSlot_relation hg0 K hsup_g with ⟨hrel_k, heven_t⟩
      have hsum_even : ∀ m ∈ K, nfCount (prP m) Ig + nfCount (prPb m) Ig =
          2 * nfCount (prPbm m) Ig := by
        intro m hm
        have hr := hrel_k m hm
        have hpm := hPm_eq m
        dsimp only [Ig] at hr hpm ⊢
        omega
      have hT_empty : T = ∅ := by
        by_contra hne
        rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨i, hiT⟩
        have hik : i.1 ≠ k₀ := (Finset.mem_filter.mp hiT).2
        have hiK : i.1 ∈ K := Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hiT))
        have hcard1 : (T.filter fun j => i.1 = j.1).card = 1 := by
          have : (T.filter fun j => i.1 = j.1) = {i} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ => Subtype.ext h.symm, fun h => by subst h; exact ⟨hiT, rfl⟩⟩
          rw [this, Finset.card_singleton]
        have hp := hP_eq i.1
        simp only [hik, if_false, zero_add, hcard1] at hp
        have hse := hsum_even i.1 hiK
        omega
      have hε₀_zero : ε₀ = 0 := by
        have hterm : ∀ m ∈ K,
            ((nfCount (prPb m) Ig : ℤ) + nfCount (prPbm m) Ig) =
              (if m = k₀ then (ε₀ : ℤ) else 0) + 2 * (nfCount (prPbm m) Ig : ℤ) := by
          intro m hm
          have hp := hP_eq m
          rw [hT_empty] at hp
          simp only [Finset.filter_empty, Finset.card_empty, add_zero] at hp
          have hse := hsum_even m hm
          split_ifs at hp ⊢ <;> omega
        have hsum_rew : (∑ m ∈ K, ((nfCount (prPb m) Ig : ℤ) + nfCount (prPbm m) Ig)) =
            (ε₀ : ℤ) + 2 * ∑ m ∈ K, (nfCount (prPbm m) Ig : ℤ) := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hk0K : k₀ ∈ K := Finset.mem_insert_self _ _
          simp [hk0K]
        rw [hsum_rew] at heven_t
        rcases heven_t with ⟨r, hr⟩
        rcases hε₀ with h0 | h1
        · exact h0
        · omega
      change fm = 1
      apply Multiplicative.toAdd.injective
      ext i
      change f i = 0
      by_cases hik : i.1 = k₀
      · have hi : i = ⟨k₀, hk₀⟩ := Subtype.ext hik
        rw [hi]
        exact (ZMod.val_eq_zero _).mp hε₀_zero
      · by_contra hne
        have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, hik⟩
        simp [hT_empty] at hiT
    · -- Surjectivity of φ
      intro q
      refine QuotientGroup.induction_on q fun u => ?_
      have hgen_zpow : ∀ (i : J) (z : ℤ), ∃ fm : Multiplicative (J →₀ ZMod 2),
          φ fm = gen i ^ z := by
        intro i z
        have hsq : gen i * gen i = 1 :=
          unitCohom_sq_eq_one (sigmaJ J) (sigmaJ_invol J) (gen i)
        have hz2 : ∀ m : ℤ, gen i ^ (m + m) = 1 := fun m => by
          have hm : gen i ^ ((2 : ℤ) * m) = (gen i ^ (2 : ℤ)) ^ m := zpow_mul (gen i) 2 m
          rw [← two_mul, hm, zpow_two, hsq, one_zpow]
        rcases Int.even_or_odd z with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨1, by rw [map_one, hz2 r]⟩
        · refine ⟨Multiplicative.ofAdd (Finsupp.single i 1), ?_⟩
          have hφ1 : φ (Multiplicative.ofAdd (Finsupp.single i 1)) = gen i := by
            change (Finsupp.single i (1 : ZMod 2)).prod (fun j a => gen j ^ a.val) = gen i
            rw [Finsupp.prod_single_index (by rw [ZMod.val_zero, pow_zero])]
            rw [ZMod.val_one, pow_one]
          rw [hφ1, zpow_add, zpow_one, two_mul, hz2 r, one_mul (gen i)]
      have hrange_zpow : ∀ (i : J) (z : ℤ), gen i ^ z ∈ φ.range := fun i z => hgen_zpow i z
      rcases unit_EJ_repr u.1 with ⟨g, s₁, s₂, hg0, hs₁, hs₂, hug, hgdvd⟩
      rcases sMon_factors J (Submonoid.mul_mem _ hs₁ hs₂) with ⟨Ks, hKsJ, hsup_s, _⟩
      rcases sMon_factors J hs₁ with ⟨Ks₁, hKs₁J, hsup_s₁, hbal_s₁⟩
      let K : Finset ℕ := insert k₀ (Ks ∪ Ks₁)
      have hKJ : ∀ k ∈ K, k ∈ J := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hku
        · exact hk₀
        · rcases Finset.mem_union.mp hku with h1 | h2
          · exact hKsJ h1
          · exact hKs₁J h2
      let Ig := Ideal.span ({g} : Set E0)
      let Is₁ := Ideal.span ({iota0 s₁} : Set E0)
      have hgI : Ig ≠ ⊥ := span_ne_bot hg0
      have hs₁0 : iota0 s₁ ≠ 0 :=
        mem_nonZeroDivisors_iff_ne_zero.mp (sMonE_le_nzd J ⟨s₁, hs₁, rfl⟩)
      have hs₁I : Is₁ ≠ ⊥ := span_ne_bot hs₁0
      have hgsσ : g * sigma0 g = iota0 s₁ ^ 2 := by
        apply IsLocalization.injective (EJ J) (sMonE_le_nzd J)
        have hσug : sigmaJ J (u.1 : EJ J) * algebraMap E0 (EJ J) (iota0 s₁) =
            algebraMap E0 (EJ J) (sigma0 g) := by
          have := congr_arg (sigmaJ J) hug
          simpa [map_mul, sigmaJ_map_E0, sigma0_iota0] using this
        have hun : (u.1 : EJ J) * sigmaJ J (u.1 : EJ J) = 1 :=
          congr_arg (fun w : (EJ J)ˣ => (w : EJ J)) u.2
        rw [map_mul, map_pow, ← hug, ← hσug]
        calc
          (u.1 : EJ J) * algebraMap E0 (EJ J) (iota0 s₁) *
              (sigmaJ J (u.1 : EJ J) * algebraMap E0 (EJ J) (iota0 s₁))
              = ((u.1 : EJ J) * sigmaJ J (u.1 : EJ J)) *
                (algebraMap E0 (EJ J) (iota0 s₁)) ^ 2 := by ring
          _ = _ := by rw [hun, one_mul]
      let nk : ℕ → ℤ := fun k => (nfCount (prP k) Is₁ : ℤ)
      let ek : ℕ → ℤ := fun k => (nfCount (prP k) Ig : ℤ) - nk k
      let ek' : ℕ → ℤ := fun k => (nfCount (prPm k) Ig : ℤ) - nk k
      let mk : ℕ → ℤ := fun k => ek k - ek' k
      have hanti : ∀ k : ℕ,
          (nfCount (prPb k) Ig : ℤ) - nk k = -ek k ∧
          (nfCount (prPbm k) Ig : ℤ) - nk k = -ek' k := by
        intro k
        have hideal : Ig * Ideal.span ({sigma0 g} : Set E0) = Is₁ ^ 2 := by
          dsimp [Ig, Is₁]
          rw [Ideal.span_singleton_mul_span_singleton, hgsσ, Ideal.span_singleton_pow]
        have hσgI : Ideal.span ({sigma0 g} : Set E0) ≠ ⊥ :=
          span_ne_bot fun h => hg0 (sigma0.injective (by simpa using h))
        have h0 := congr_arg (nfCount (prSlot k 0)) hideal
        rw [nfCount_mul _ hgI hσgI, nfCount_sigma0 k 0 hg0, nfCount_pow] at h0
        have h1 := congr_arg (nfCount (prSlot k 1)) hideal
        rw [nfCount_mul _ hgI hσgI, nfCount_sigma0 k 1 hg0, nfCount_pow] at h1
        have hb1 : nfCount (prSlot k 1) Is₁ = nfCount (prSlot k 0) Is₁ := hbal_s₁ k 1
        rw [hb1] at h1
        change nfCount (prP k) Ig + nfCount (prPb k) Ig = 2 * nfCount (prP k) Is₁ at h0
        change nfCount (prPm k) Ig + nfCount (prPbm k) Ig = 2 * nfCount (prP k) Is₁ at h1
        dsimp only [ek, ek', nk]
        omega
      have hsup_g : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors Ig,
          ∃ k ∈ K, ∃ idx : Fin 4, P = prSlot k idx := by
        intro P hP
        rcases hgdvd with ⟨h, hh⟩
        have hIs : Ideal.span ({iota0 (s₁ * s₂)} : Set E0) ≠ ⊥ :=
          span_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp
            (sMonE_le_nzd J ⟨s₁ * s₂, Submonoid.mul_mem _ hs₁ hs₂, rfl⟩))
        have hC0 : Ideal.span ({h} : Set E0) ≠ ⊥ := fun h0 =>
          hIs (by rw [hh, ← Ideal.span_singleton_mul_span_singleton, h0, Ideal.mul_bot])
        have hPs : P ∈ UniqueFactorizationMonoid.normalizedFactors
            (Ideal.span ({iota0 (s₁ * s₂)} : Set E0)) := by
          rw [hh, ← Ideal.span_singleton_mul_span_singleton,
            UniqueFactorizationMonoid.normalizedFactors_mul hgI hC0]
          exact Multiset.mem_add.mpr (Or.inl hP)
        rcases hsup_s P hPs with ⟨k, hk, idx, rfl⟩
        exact ⟨k, Finset.mem_insert_of_mem (Finset.mem_union_left _ hk), idx, rfl⟩
      rcases principal_prSlot_relation hg0 K hsup_g with ⟨_, heven_g⟩
      have heven_mk : Even (∑ k ∈ K, mk k) := by
        have hrew : (∑ k ∈ K, mk k) =
            2 * (∑ k ∈ K, (nfCount (prPbm k) Ig : ℤ)) -
              ∑ k ∈ K, ((nfCount (prPb k) Ig : ℤ) + nfCount (prPbm k) Ig) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rcases hanti k with ⟨ha1, ha2⟩
          dsimp [mk, ek, ek'] at ha1 ha2 ⊢
          omega
        rw [hrew]
        rcases heven_g with ⟨r, hr⟩
        dsimp only [Ig] at hr ⊢
        refine ⟨(∑ k ∈ K, (nfCount (prPbm k) (Ideal.span ({g} : Set E0)) : ℤ)) - r, ?_⟩
        omega
      rcases heven_mk with ⟨r, hr⟩
      -- Construct matching cocycle u_match and coboundary cb:
      let Ksub : Finset J := K.attach.map
        { toFun := fun x : {n // n ∈ K} => (⟨x.1, hKJ x.1 x.2⟩ : J)
          inj' := fun x y h => Subtype.ext (congr_arg (fun z : J => z.1) h) }
      let cb : normOneSubgrp (sigmaJ J) :=
        ∏ i ∈ Ksub, coboundaryHom (sigmaJ J) (sigmaJ_invol J) (xaUnitEJ i.2) ^ (ek' i.1)
      let Kerase : Finset J := Ksub.filter fun i => i.1 ≠ k₀
      let um : normOneSubgrp (sigmaJ J) :=
        wCocycle hk₀ ^ r * ∏ i ∈ Kerase, uCocycle hk₀ i.2 ^ (mk i.1)
      -- Show u * cb * um⁻¹ is an E₀-unit (constant of norm 1), hence in coboundarySubgrp.
      let diff : normOneSubgrp (sigmaJ J) := u * cb * um⁻¹
      have hdiff_const : ∃ c : ℂ, c * conjC c = 1 ∧
          (diff.1 : EJ J) = algebraMap E0 (EJ J) (algebraMap ℂ E0 c) := by
        have hx0 : xE0 ≠ 0 := fun h0 =>
          WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero (W' := wCurve ℂ) 0
            (by simpa [WeierstrassCurve.Affine.CoordinateRing.XClass, xE0] using h0)
        have hxa0 : ∀ l : ℕ, xE0 - algebraMap ℂ E0 (aSeq l) ≠ 0 := fun l h0 => by
          apply WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero (W' := wCurve ℂ) (aSeq l)
          rw [WeierstrassCurve.Affine.CoordinateRing.XClass, map_sub]
          exact h0
        have hxca0 : ∀ l : ℕ, xE0 - algebraMap ℂ E0 (conjC (aSeq l)) ≠ 0 := fun l h0 => by
          apply WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero
            (W' := wCurve ℂ) (conjC (aSeq l))
          rw [WeierstrassCurve.Affine.CoordinateRing.XClass, map_sub]
          exact h0
        have hcnt_slot_eq : ∀ k (s : Fin 4) l (t : Fin 4),
            nfCount (prSlot k s) (prSlot l t) = if k = l ∧ s = t then 1 else 0 := by
          intro k s l t
          rw [nfCount_prime_eq (prSlot_prime k s) (prSlot_prime l t)]
          have : (prSlot k s = prSlot l t) ↔ k = l ∧ s = t :=
            ⟨fun h => Prod.mk.inj (@prSlot_injective (k, s) (l, t) h),
             fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
          simp [this]
        have hnv_cb_one : ∀ k (s : Fin 4) (i : J),
            netValJ J k s (coboundaryHom (sigmaJ J) (sigmaJ_invol J) (xaUnitEJ i.2)).1 =
              if k = i.1 then (match s with | 0 => -1 | 1 => -1 | 2 => 1 | 3 => 1) else 0 := by
          intro k s i
          rw [netValJ_spec J k s _ (xE0 - algebraMap ℂ E0 (conjC (aSeq i.1)))
            (xE0 - algebraMap ℂ E0 (aSeq i.1)) (hxca0 i.1) (hxa0 i.1) (by
              change (xcaUnitEJ i.2 : EJ J) * ↑(xaUnitEJ i.2)⁻¹ * (xaUnitEJ i.2 : EJ J) = _
              rw [mul_assoc, Units.inv_mul, mul_one, xcaUnitEJ_val])]
          rw [span_x_sub_ca, span_x_sub_a]
          have hp0 : ∀ l, prP l = prSlot l 0 := fun _ => rfl
          have hp1 : ∀ l, prPm l = prSlot l 1 := fun _ => rfl
          have hp2 : ∀ l, prPb l = prSlot l 2 := fun _ => rfl
          have hp3 : ∀ l, prPbm l = prSlot l 3 := fun _ => rfl
          simp only [hp0, hp1, hp2, hp3]
          rw [
            nfCount_mul _ (prSlot_ne_bot i.1 2) (prSlot_ne_bot i.1 3),
            nfCount_mul _ (prSlot_ne_bot i.1 0) (prSlot_ne_bot i.1 1)]
          change (↑(nfCount (prSlot k s) (prSlot i.1 2) +
              nfCount (prSlot k s) (prSlot i.1 3)) : ℤ) -
            ↑(nfCount (prSlot k s) (prSlot i.1 0) + nfCount (prSlot k s) (prSlot i.1 1)) = _
          simp only [hcnt_slot_eq]
          by_cases hki : k = i.1
          · fin_cases s <;> simp [hki]
          · simp [hki]
        have hnv_w : ∀ k (s : Fin 4),
            netValJ J k s (wCocycle hk₀).1 =
              if k = k₀ then (match s with | 0 => 2 | 1 => 0 | 2 => -2 | 3 => 0) else 0 := by
          intro k s
          rw [netValJ_spec J k s _ (ellElem k₀ ^ 2)
            (xE0 * (xE0 - algebraMap ℂ E0 (conjC (aSeq k₀))) ^ 2)
            (pow_ne_zero 2 (ellElem_ne_zero k₀))
            (mul_ne_zero hx0 (pow_ne_zero 2 (hxca0 k₀))) (wCocycle_cross hk₀)]
          rw [← Ideal.span_singleton_pow, nfCount_pow, span_ellElem,
            ← Ideal.span_singleton_mul_span_singleton,
            nfCount_mul _ (span_ne_bot hx0) (span_ne_bot (pow_ne_zero 2 (hxca0 k₀))),
            span_xE0, ← Ideal.span_singleton_pow, nfCount_pow, span_x_sub_ca]
          have hp0 : ∀ l, prP l = prSlot l 0 := fun _ => rfl
          have hp2 : ∀ l, prPb l = prSlot l 2 := fun _ => rfl
          have hp3 : ∀ l, prPbm l = prSlot l 3 := fun _ => rfl
          simp only [hp0, hp2, hp3]
          rw [nfCount_mul _ (mul_ne_zero prT_ne_bot (prSlot_ne_bot k₀ 0)) (prSlot_ne_bot k₀ 3),
            nfCount_mul _ prT_ne_bot (prSlot_ne_bot k₀ 0),
            nfCount_mul _ prT_ne_bot prT_ne_bot,
            nfCount_mul _ (prSlot_ne_bot k₀ 2) (prSlot_ne_bot k₀ 3),
            nfCount_prime_eq (prSlot_prime k s) prT_prime, if_neg (prSlot_ne_prT k s)]
          change (↑(2 * (0 + nfCount (prSlot k s) (prSlot k₀ 0) +
              nfCount (prSlot k s) (prSlot k₀ 3))) : ℤ) -
            ↑(0 + 0 + 2 * (nfCount (prSlot k s) (prSlot k₀ 2) +
              nfCount (prSlot k s) (prSlot k₀ 3))) = _
          simp only [hcnt_slot_eq]
          by_cases hkk0 : k = k₀
          · fin_cases s <;> simp [hkk0]
          · simp [hkk0]
        have hnv_u_gen : ∀ k (s : Fin 4) (i : J), i.1 ≠ k₀ →
            netValJ J k s (uCocycle hk₀ i.2).1 =
              (if k = i.1 then (match s with | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0) else 0) -
              (if k = k₀ then (match s with | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0) else 0) := by
          intro k s i hik
          rw [netValJ_spec J k s _ (ellElem i.1 * (xE0 - algebraMap ℂ E0 (conjC (aSeq k₀))))
            (ellElem k₀ * (xE0 - algebraMap ℂ E0 (conjC (aSeq i.1))))
            (mul_ne_zero (ellElem_ne_zero i.1) (hxca0 k₀))
            (mul_ne_zero (ellElem_ne_zero k₀) (hxca0 i.1)) (uCocycle_cross hk₀ i.2)]
          simp only [← Ideal.span_singleton_mul_span_singleton]
          rw [nfCount_mul _ (span_ne_bot (ellElem_ne_zero i.1))
              (span_ne_bot (hxca0 k₀)),
            nfCount_mul _ (span_ne_bot (ellElem_ne_zero k₀))
              (span_ne_bot (hxca0 i.1)),
            span_ellElem, span_ellElem, span_x_sub_ca, span_x_sub_ca]
          have hp0 : ∀ l, prP l = prSlot l 0 := fun _ => rfl
          have hp2 : ∀ l, prPb l = prSlot l 2 := fun _ => rfl
          have hp3 : ∀ l, prPbm l = prSlot l 3 := fun _ => rfl
          simp only [hp0, hp2, hp3]
          rw [
            nfCount_mul _ (mul_ne_zero prT_ne_bot (prSlot_ne_bot i.1 0)) (prSlot_ne_bot i.1 3),
            nfCount_mul _ prT_ne_bot (prSlot_ne_bot i.1 0),
            nfCount_mul _ (mul_ne_zero prT_ne_bot (prSlot_ne_bot k₀ 0)) (prSlot_ne_bot k₀ 3),
            nfCount_mul _ prT_ne_bot (prSlot_ne_bot k₀ 0),
            nfCount_mul _ (prSlot_ne_bot k₀ 2) (prSlot_ne_bot k₀ 3),
            nfCount_mul _ (prSlot_ne_bot i.1 2) (prSlot_ne_bot i.1 3),
            nfCount_prime_eq (prSlot_prime k s) prT_prime, if_neg (prSlot_ne_prT k s)]
          change (↑(0 + nfCount (prSlot k s) (prSlot i.1 0) +
              nfCount (prSlot k s) (prSlot i.1 3) +
              (nfCount (prSlot k s) (prSlot k₀ 2) + nfCount (prSlot k s) (prSlot k₀ 3))) : ℤ) -
            ↑(0 + nfCount (prSlot k s) (prSlot k₀ 0) +
              nfCount (prSlot k s) (prSlot k₀ 3) +
              (nfCount (prSlot k s) (prSlot i.1 2) + nfCount (prSlot k s) (prSlot i.1 3))) = _
          simp only [hcnt_slot_eq]
          by_cases hki : k = i.1
          · subst hki; fin_cases s <;> simp [hik]
          · by_cases hkk0 : k = k₀
            · subst hkk0; fin_cases s <;> simp [hik.symm]
            · simp [hki, hkk0]
        have hnv_u0 : ∀ k (s : Fin 4),
            netValJ J k s u.1 =
              if k ∈ K then
                (match s with | 0 => ek k | 1 => ek' k | 2 => -ek k | 3 => -ek' k)
              else 0 := by
          intro k s
          rw [netValJ_spec J k s u.1 g (iota0 s₁) hg0 hs₁0 hug]
          have hbal := hbal_s₁ k s
          rcases hanti k with ⟨ha1, ha2⟩
          by_cases hkK : k ∈ K
          · rw [if_pos hkK]
            fin_cases s
            · rfl
            · change (nfCount (prPm k) Ig : ℤ) - nfCount (prSlot k 1) Is₁ = ek' k
              rw [hbal_s₁ k 1]
            · change (nfCount (prPb k) Ig : ℤ) - nfCount (prSlot k 2) Is₁ = -ek k
              rw [hbal_s₁ k 2]; exact ha1
            · change (nfCount (prPbm k) Ig : ℤ) - nfCount (prSlot k 3) Is₁ = -ek' k
              rw [hbal_s₁ k 3]; exact ha2
          · rw [if_neg hkK]
            have h0g : nfCount (prSlot k s) Ig = 0 := by
              let _ : DecidableEq (Ideal E0) := Classical.decEq _
              refine Multiset.count_eq_zero.mpr fun hm => hkK ?_
              rcases hsup_g _ hm with ⟨l, hl, t, heq⟩
              exact (Prod.mk.inj (@prSlot_injective (k, s) (l, t) heq)).1 ▸ hl
            have h0s : nfCount (prSlot k s) Is₁ = 0 := by
              let _ : DecidableEq (Ideal E0) := Classical.decEq _
              refine Multiset.count_eq_zero.mpr fun hm => hkK ?_
              rcases hsup_s₁ _ hm with ⟨l, hl, t, heq⟩
              have hlK : l ∈ K := Finset.mem_insert_of_mem (Finset.mem_union_right _ hl)
              exact (Prod.mk.inj (@prSlot_injective (k, s) (l, t) heq)).1 ▸ hlK
            change (nfCount (prSlot k s) Ig : ℤ) - nfCount (prSlot k s) Is₁ = 0
            simp [h0g, h0s]
        have hnv_diff : ∀ k (s : Fin 4), netValJ J k s diff.1 = 0 := by
          intro k s
          have hval : diff.1 = u.1 * cb.1 * um.1⁻¹ := rfl
          rw [hval, netValJ_mul J, netValJ_mul J, netValJ_inv J]
          have hcb_v : netValJ J k s cb.1 =
              if k ∈ K then
                (match s with | 0 => -ek' k | 1 => -ek' k | 2 => ek' k | 3 => ek' k)
              else 0 := by
            have hcb1 : cb.1 = ∏ i ∈ Ksub,
                (coboundaryHom (sigmaJ J) (sigmaJ_invol J) (xaUnitEJ i.2)).1 ^ (ek' i.1) := by
              dsimp [cb]
              rw [SubmonoidClass.coe_finsetProd]
              exact Finset.prod_congr rfl fun _ _ => rfl
            rw [hcb1, netValJ_prod J]
            have hterm : ∀ i ∈ Ksub,
                netValJ J k s ((coboundaryHom (sigmaJ J) (sigmaJ_invol J) (xaUnitEJ i.2)).1 ^
                  (ek' i.1)) =
                if k = i.1 then
                  (match s with | 0 => -ek' k | 1 => -ek' k | 2 => ek' k | 3 => ek' k)
                else 0 := by
              intro i _
              rw [netValJ_zpow J, hnv_cb_one]
              split_ifs with hki
              · subst hki; fin_cases s <;> simp
              · simp
            rw [Finset.sum_congr rfl hterm]
            simp only [Ksub, Finset.sum_map]
            refine (Finset.sum_attach K fun l =>
              if k = l then
                (match s with | 0 => -ek' k | 1 => -ek' k | 2 => ek' k | 3 => ek' k)
              else 0).trans ?_
            rw [Finset.sum_ite_eq]
          have hum_v : netValJ J k s um.1 =
              if k ∈ K then
                (match s with | 0 => mk k | 1 => 0 | 2 => -mk k | 3 => 0)
              else 0 := by
            have hum1 : um.1 = (wCocycle hk₀).1 ^ r *
                ∏ i ∈ Kerase, (uCocycle hk₀ i.2).1 ^ (mk i.1) := by
              simp only [um, Subgroup.coe_mul, SubmonoidClass.coe_finsetProd,
                SubgroupClass.coe_zpow]
            rw [hum1, netValJ_mul J, netValJ_zpow J, hnv_w, netValJ_prod J]
            have hsum_er : (∑ i ∈ Kerase, netValJ J k s ((uCocycle hk₀ i.2).1 ^ (mk i.1))) =
                (∑ l ∈ K.erase k₀, if k = l then
                  (match s with | 0 => mk l | 1 => 0 | 2 => -mk l | 3 => 0) else 0) -
                (if k = k₀ then
                  (∑ l ∈ K.erase k₀,
                    (match s with | 0 => mk l | 1 => 0 | 2 => -mk l | 3 => 0))
                 else 0) := by
              have h1 : ∀ i ∈ Kerase, netValJ J k s ((uCocycle hk₀ i.2).1 ^ (mk i.1)) =
                  (if k = i.1 then
                    (match s with | 0 => mk i.1 | 1 => 0 | 2 => -mk i.1 | 3 => 0) else 0) -
                  (if k = k₀ then
                    (match s with | 0 => mk i.1 | 1 => 0 | 2 => -mk i.1 | 3 => 0) else 0) := by
                intro i hi
                have hik : i.1 ≠ k₀ := (Finset.mem_filter.mp hi).2
                rw [netValJ_zpow J, hnv_u_gen k s i hik, mul_sub]
                by_cases h1 : k = i.1 <;> by_cases h2 : k = k₀ <;>
                  (fin_cases s <;> simp [h1, h2])
              rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
              have hbij : ∀ fn : ℕ → ℤ, (∑ i ∈ Kerase, fn i.1) = ∑ l ∈ K.erase k₀, fn l := by
                intro fn
                refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
                · intro i hi
                  rcases Finset.mem_filter.mp hi with ⟨hiK, hik⟩
                  rcases Finset.mem_map.mp hiK with ⟨⟨l, hl⟩, _, rfl⟩
                  exact Finset.mem_erase.mpr ⟨hik, hl⟩
                · intro _ _ _ _ h; exact Subtype.ext h
                · intro l hl
                  rcases Finset.mem_erase.mp hl with ⟨hlk, hlK⟩
                  exact ⟨⟨l, hKJ l hlK⟩, Finset.mem_filter.mpr
                    ⟨Finset.mem_map.mpr ⟨⟨l, hlK⟩, Finset.mem_attach _ _, rfl⟩, hlk⟩, rfl⟩
                · intro _ _; rfl
              clear h1
              refine congr_arg₂ Sub.sub ?_ ?_
              · exact hbij fun l =>
                  if k = l then (match s with | 0 => mk l | 1 => 0 | 2 => -mk l | 3 => 0) else 0
              · refine (hbij fun l =>
                  if k = k₀ then (match s with | 0 => mk l | 1 => 0 | 2 => -mk l | 3 => 0)
                  else 0).trans ?_
                split_ifs <;> simp
            rw [hsum_er]
            have hk0K : k₀ ∈ K := Finset.mem_insert_self _ _
            have hmk0 : mk k₀ + ∑ l ∈ K.erase k₀, mk l = 2 * r := by
              rw [Finset.add_sum_erase K mk hk0K, hr, two_mul]
            by_cases hkk0 : k = k₀
            · subst hkk0
              simp only [if_true, hk0K, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
                Finset.sum_ite_eq, if_false]
              fin_cases s <;> simp <;> omega
            · have hk_er : k ∈ K.erase k₀ ↔ k ∈ K := Finset.mem_erase.trans (and_iff_right hkk0)
              simp only [hkk0, if_false, mul_zero, zero_add, sub_zero, Finset.sum_ite_eq, hk_er]
          rw [hnv_u0, hcb_v, hum_v]
          by_cases hkK : k ∈ K
          · simp only [if_pos hkK]
            dsimp [mk]
            fin_cases s <;> (dsimp only; omega)
          · simp [if_neg hkK]
        -- Vanishing of netValJ J shows gd and iota0 sd₁ generate the same ideal in E0.
        rcases unit_EJ_repr diff.1 with ⟨gd, sd₁, sd₂, hgd0, hsd₁, hsd₂, hdgd, hgddvd⟩
        have hsd₁0 : iota0 sd₁ ≠ 0 :=
          mem_nonZeroDivisors_iff_ne_zero.mp (sMonE_le_nzd J ⟨sd₁, hsd₁, rfl⟩)
        rcases sMon_factors J (Submonoid.mul_mem _ hsd₁ hsd₂) with ⟨Kd₁, _, hsup_d₁, _⟩
        rcases sMon_factors J hsd₁ with ⟨Kd₂, _, hsup_d₂, _⟩
        let Kd : Finset ℕ := Kd₁ ∪ Kd₂
        have hspan_eq : Ideal.span ({gd} : Set E0) = Ideal.span ({iota0 sd₁} : Set E0) := by
          have hgdI : Ideal.span ({gd} : Set E0) ≠ ⊥ := span_ne_bot hgd0
          have hsdI : Ideal.span ({iota0 sd₁} : Set E0) ≠ ⊥ :=
            span_ne_bot hsd₁0
          have hsup1 : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors
              (Ideal.span ({gd} : Set E0)), ∃ k ∈ Kd, ∃ s : Fin 4, P = prSlot k s := by
            intro P hP
            rcases hgddvd with ⟨h, hh⟩
            have hIs : Ideal.span ({iota0 (sd₁ * sd₂)} : Set E0) ≠ ⊥ :=
              span_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp
                (sMonE_le_nzd J ⟨sd₁ * sd₂, Submonoid.mul_mem _ hsd₁ hsd₂, rfl⟩))
            have hC0 : Ideal.span ({h} : Set E0) ≠ ⊥ := fun h0 =>
              hIs (by rw [hh, ← Ideal.span_singleton_mul_span_singleton, h0, Ideal.mul_bot])
            have hPs : P ∈ UniqueFactorizationMonoid.normalizedFactors
                (Ideal.span ({iota0 (sd₁ * sd₂)} : Set E0)) := by
              rw [hh, ← Ideal.span_singleton_mul_span_singleton,
                UniqueFactorizationMonoid.normalizedFactors_mul hgdI hC0]
              exact Multiset.mem_add.mpr (Or.inl hP)
            rcases hsup_d₁ P hPs with ⟨k, hk, s, rfl⟩
            exact ⟨k, Finset.mem_union_left _ hk, s, rfl⟩
          have hsup2 : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors
              (Ideal.span ({iota0 sd₁} : Set E0)), ∃ k ∈ Kd, ∃ s : Fin 4, P = prSlot k s := by
            intro P hP
            rcases hsup_d₂ P hP with ⟨k, hk, s, rfl⟩
            exact ⟨k, Finset.mem_union_right _ hk, s, rfl⟩
          rw [ideal_eq_prod_prSlot hgdI Kd hsup1, ideal_eq_prod_prSlot hsdI Kd hsup2]
          refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun s _ => ?_
          have h0 := hnv_diff k s
          rw [netValJ_spec J k s diff.1 gd (iota0 sd₁) hgd0 hsd₁0 hdgd] at h0
          congr 1
          omega
        rcases Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm with ⟨ζ, hζ⟩
        rcases E0_units_eq_C ζ with ⟨c, _, hcζ⟩
        have hdiff_val : (diff.1 : EJ J) = algebraMap E0 (EJ J) (algebraMap ℂ E0 c) := by
          have hs_ne : algebraMap E0 (EJ J) (iota0 sd₁) ≠ 0 := fun h =>
            hsd₁0 (IsLocalization.injective (EJ J) (sMonE_le_nzd J) (by simpa using h))
          apply mul_right_cancel₀ hs_ne
          rw [hdgd, ← hζ, hcζ, map_mul, mul_comm]
        have hcnorm : c * conjC c = 1 := by
          have hn : (diff.1 : EJ J) * sigmaJ J (diff.1 : EJ J) = 1 :=
            congr_arg (fun w : (EJ J)ˣ => (w : EJ J)) diff.2
          rw [hdiff_val, sigmaJ_map_E0, sigma0_algC, ← map_mul, ← map_mul] at hn
          have hE0 : algebraMap ℂ E0 (c * conjC c) = algebraMap ℂ E0 1 :=
            IsLocalization.injective (EJ J) (sMonE_le_nzd J) (by simpa using hn)
          exact FaithfulSMul.algebraMap_injective ℂ E0 hE0
        exact ⟨c, hcnorm, hdiff_val⟩
      rcases hdiff_const with ⟨c, hcnorm, hdiff_val⟩
      rcases const_norm_one_mem_coboundary J hcnorm with ⟨cu, hcu_val, hcu_cb⟩
      have hdiff_eq_cu : diff = cu := Subtype.ext (Units.ext (hdiff_val.trans hcu_val.symm))
      have hdiff_cb : (QuotientGroup.mk diff : UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hdiff_eq_cu ▸ hcu_cb)
      have hcb_q : (QuotientGroup.mk cb : UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J)) = 1 := by
        change QuotientGroup.mk' (coboundarySubgrp (sigmaJ J) (sigmaJ_invol J)) cb = 1
        simp only [cb, map_prod, map_zpow, QuotientGroup.mk'_apply]
        refine Finset.prod_eq_one fun i _ => ?_
        have h1 : (QuotientGroup.mk
            (coboundaryHom (sigmaJ J) (sigmaJ_invol J) (xaUnitEJ i.2)) :
            UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J)) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ⟨xaUnitEJ i.2, rfl⟩
        rw [h1, one_zpow]
      have hu_eq_um : (QuotientGroup.mk u : UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J)) =
          QuotientGroup.mk um := by
        change QuotientGroup.mk' (coboundarySubgrp (sigmaJ J) (sigmaJ_invol J))
          (u * cb * um⁻¹) = 1 at hdiff_cb
        rw [map_mul, map_mul, map_inv] at hdiff_cb
        change (QuotientGroup.mk u : UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J)) *
          QuotientGroup.mk cb * (QuotientGroup.mk um)⁻¹ = 1 at hdiff_cb
        have hu1 : (QuotientGroup.mk u : UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J)) * 1 =
            QuotientGroup.mk u :=
          @mul_one (UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J)) _ (QuotientGroup.mk u)
        rw [hcb_q, hu1] at hdiff_cb
        exact eq_of_mul_inv_eq_one hdiff_cb
      rw [hu_eq_um]
      have hum_in : (QuotientGroup.mk um : UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J)) ∈
          φ.range := by
        change QuotientGroup.mk' (coboundarySubgrp (sigmaJ J) (sigmaJ_invol J)) um ∈ φ.range
        simp only [um, map_mul, map_zpow, map_prod, QuotientGroup.mk'_apply]
        refine Subgroup.mul_mem _ ?_ ?_
        · have hgk0 : gen ⟨k₀, hk₀⟩ = QuotientGroup.mk (wCocycle hk₀) := by simp [gen]
          rw [← hgk0]
          exact hrange_zpow ⟨k₀, hk₀⟩ r
        · exact prod_mem fun i hi => by
            have hik : i.1 ≠ k₀ := (Finset.mem_filter.mp hi).2
            have hgi : gen i = QuotientGroup.mk (uCocycle hk₀ i.2) := by simp [gen, hik]
            rw [← hgi]
            exact hrange_zpow i (mk i.1)
      exact hum_in
  · -- Empty case `J = ∅`: every element of `sMon ∅` is `1`, so `(EJ ∅)ˣ = ℂˣ` and `H^1 = 1`.
    have hJempty : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hJ
    have hsMon_one : ∀ s ∈ sMon J, s = 1 := fun s hs =>
      Submonoid.closure_induction (by rintro _ ⟨k, hk, _⟩; simp [hJempty] at hk)
        rfl (fun _ _ _ _ h₁ h₂ => by rw [h₁, h₂, mul_one]) hs
    have htriv : ∀ q : UnitCohom (EJ J) (sigmaJ J) (sigmaJ_invol J), q = 1 := by
      intro q
      refine QuotientGroup.induction_on q fun u => ?_
      rcases unit_EJ_repr u.1 with ⟨g, s₁, s₂, _, hs₁, hs₂, hug, hgdvd⟩
      rw [hsMon_one s₁ hs₁, map_one, map_one, mul_one] at hug
      rw [hsMon_one s₁ hs₁, hsMon_one s₂ hs₂, mul_one, map_one] at hgdvd
      rcases isUnit_of_dvd_one hgdvd with ⟨ζ, hζ⟩
      rcases E0_units_eq_C ζ with ⟨c, _, hc⟩
      have hu_val : (u.1 : EJ J) = algebraMap E0 (EJ J) (algebraMap ℂ E0 c) := by
        simpa [← hζ, hc] using hug
      have hcnorm : c * conjC c = 1 := by
        have hn : (u.1 : EJ J) * sigmaJ J (u.1 : EJ J) = 1 :=
          congr_arg (fun w : (EJ J)ˣ => (w : EJ J)) u.2
        rw [hu_val, sigmaJ_map_E0, sigma0_algC, ← map_mul, ← map_mul] at hn
        exact FaithfulSMul.algebraMap_injective ℂ E0
          (IsLocalization.injective (EJ J) (sMonE_le_nzd J) (by simpa using hn))
      rcases const_norm_one_mem_coboundary J hcnorm with ⟨cu, hcu_val, hcu_cb⟩
      have hueq : u = cu := Subtype.ext (Units.ext (hu_val.trans hcu_val.symm))
      exact (QuotientGroup.eq_one_iff _).mpr (hueq ▸ hcu_cb)
    have _ : IsEmpty J := by simp [hJempty]
    exact
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun q => (htriv q).symm
        right_inv := fun fm => by
          apply Multiplicative.toAdd.injective
          ext i
          exact IsEmpty.elim inferInstance i
        map_mul' := fun _ _ => (mul_one 1).symm }

private noncomputable def capitulationKernelEquivJ (J : Set ℕ) :
    MonoidHom.ker (ClassGroup.extendedHom (DJ J) (integralClosure (DJ J) (LJ J))) ≃*
      Multiplicative (J →₀ ZMod 2) :=
  (kerEquivKerEJ J).trans
    ((capitulationEquivCohom (isUnit_two_DJ J) (jEJ_sq J) (EJ_span_DJ J)
      (sigmaJ J) (sigmaJ_invol J) (sigmaJ_fix_DJ J) (sigmaJ_jEJ J)).trans
      (cohomEquivFinsupp J))

private noncomputable def finsuppUnivEquiv :
    ((Set.univ : Set ℕ) →₀ ZMod 2) ≃+ (ℕ →₀ ZMod 2) :=
  (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) (Equiv.Set.univ ℕ)).toAddEquiv

private noncomputable def finsuppRangeEquivFun (N : ℕ) :
    (({k : ℕ | k < N} : Set ℕ) →₀ ZMod 2) ≃+ (Fin N → ZMod 2) := by
  let eIdx : ({k : ℕ | k < N} : Set ℕ) ≃ Fin N :=
    { toFun := fun i => ⟨i.1, i.2⟩
      invFun := fun i => ⟨i.1, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) eIdx).toAddEquiv.trans
    { toFun := fun f i => f i
      invFun := fun f => Finsupp.equivFunOnFinite.symm f
      left_inv := fun f => by ext i; simp
      right_inv := fun f => by ext i; simp
      map_add' := fun _ _ => rfl }

end LocalizedFamily

/-! ### Section 6: Public main theorems and exact resolution of MathOverflow 241808 -/

@[expose] public section

namespace Mathoverflow241808

/-- Unramified quadratic Galois descent for the capitulation kernel of a Dedekind domain
(after Samuel 1964 and Fossum 1973, Ch. IV, Section 16, Theorem 16.1): if `E = D[j]` with
`j ^ 2 = -1` and `IsUnit (2 : D)` is an extension of Dedekind domains admitting an involutive
automorphism `σ` fixing `D` and negating `j`, then the capitulation kernel
`MonoidHom.ker (ClassGroup.extendedHom D E)` is canonically isomorphic to the first Galois
cohomology group `Z^1 / B^1` of the unit group `Eˣ`. -/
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
    Nonempty (MonoidHom.ker (ClassGroup.extendedHom D E) ≃* (Z1 ⧸ B1)) :=
  ⟨capitulationEquivCohom h2 hj hspan σ hσ hσD hσj⟩

/-- Exact finite `2`-rank realization on finitely generated real elliptic Dedekind domains: for
every `N : ℕ`, there exist a finitely generated `ℝ`-algebra Dedekind domain `D` of characteristic
zero (not a field), its fraction field `K`, and a quadratic field extension `L / K`
(`Module.finrank K L = 2`) whose integral closure `E` of `D` in `L` is a Dedekind domain with
capitulation kernel isomorphic to `Multiplicative (Fin N → ZMod 2)` of order `2 ^ N`. -/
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
  let J : Set ℕ := {k : ℕ | k < N}
  rcases finiteType_DJ_range N with ⟨algR, hft⟩
  refine ⟨DJ J, inferInstance, inferInstance, charZero_DJ J, inferInstance, algR, hft,
    KJ J, inferInstance, inferInstance, inferInstance,
    LJ J, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    not_isField_DJ J, finrank_KJLJ J, isDedekind_intClosure J,
    ⟨(capitulationKernelEquivJ J).trans (finsuppRangeEquivFun N).toMultiplicative⟩⟩

/-- Exact countably infinite capitulation kernel in a quadratic extension of a characteristic-zero
Dedekind domain: there exist a Dedekind domain `D` (`CharZero D`, `¬ IsField D`), its perfect
fraction field `K`, and a quadratic field extension `L / K` (`Module.finrank K L = 2`) whose
integral closure `E` of `D` in `L` is a Dedekind domain such that
`MonoidHom.ker (ClassGroup.extendedHom D E)` is isomorphic as a group to the countably infinite
elementary abelian `2`-group `Multiplicative (ℕ →₀ ZMod 2)`. -/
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
        Multiplicative (ℕ →₀ ZMod 2)) :=
  let J : Set ℕ := Set.univ
  ⟨DJ J, inferInstance, inferInstance, charZero_DJ J, inferInstance,
    KJ J, inferInstance, inferInstance, inferInstance,
    LJ J, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    not_isField_DJ J, finrank_KJLJ J, isDedekind_intClosure J,
    ⟨(capitulationKernelEquivJ J).trans finsuppUnivEquiv.toMultiplicative⟩⟩

/-- Affirmative resolution of MathOverflow 241808 (Benjamin L. Weiss, 2016): the capitulation
kernel `MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L))` of a Dedekind domain `D`
in a finite extension `L` of its fraction field `K` can be infinite. -/
theorem mathoverflow_241808 :
    ¬ ∀ (D : Type) [CommRing D] [IsDomain D] [IsDedekindDomain D]
        (K : Type) [Field K] [Algebra D K] [IsFractionRing D K]
        (L : Type) [Field L] [Algebra K L] [Algebra D L]
        [IsScalarTower D K L] [Module.Finite K L]
        [Module.IsTorsionFree D (integralClosure D L)],
        Finite (MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L))) := by
  intro hfin
  rcases infinite_capitulationKernel_equiv with
    ⟨D, _, _, _, _, K, _, _, _, L, _, _, _, _, _, _, _, _, _, ⟨e⟩⟩
  have hF : Finite (MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L))) :=
    hfin D K L
  have hinf : Function.Injective
      (fun n : ℕ => e.symm (Multiplicative.ofAdd (Finsupp.single n (1 : ZMod 2)))) := by
    intro m n hmn
    have h1 : Finsupp.single m (1 : ZMod 2) = Finsupp.single n (1 : ZMod 2) :=
      Multiplicative.ofAdd.injective (e.symm.injective hmn)
    by_contra hne
    have : (1 : ZMod 2) = 0 := by
      have hc := congr_arg (fun f : ℕ →₀ ZMod 2 => f m) h1
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hc
      exact hc
    exact one_ne_zero this
  exact hF.not_infinite (Infinite.of_injective _ hinf)

end Mathoverflow241808

end

set_option linter.hashCommand false in
/--
info: 'Mathoverflow241808.capitulationKernel_equiv_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow241808.capitulationKernel_equiv_cohomology

set_option linter.hashCommand false in
/--
info: 'Mathoverflow241808.finite_rank_capitulationKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow241808.finite_rank_capitulationKernel

set_option linter.hashCommand false in
/--
info: 'Mathoverflow241808.infinite_capitulationKernel_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow241808.infinite_capitulationKernel_equiv

set_option linter.hashCommand false in
/--
info: 'Mathoverflow241808.mathoverflow_241808' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow241808.mathoverflow_241808

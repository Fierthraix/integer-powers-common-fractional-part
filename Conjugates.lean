import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Tactic.LinearCombination

/-! Two real numbers with nonzero sum are determined, up to permutation,
by their sum and the unordered pair of absolute values. -/
namespace Radical
open Complex

theorem rigid {u v : ℝ} {x y : ℂ} {m : ℕ} (hm : 0 < m) (ne : u+v ≠ 0)
    (sum : x+y = (u : ℂ)+v) (h1 : x^m = (u : ℂ)^m) (h2 : y^m = (v : ℂ)^m) :
    x = u ∧ y = v := by
  have e1 := (pow_left_inj₀ (normSq_nonneg x) (normSq_nonneg (u : ℂ)) hm.ne').mp
    (by rw [← map_pow,← map_pow,h1])
  have e2 := (pow_left_inj₀ (normSq_nonneg y) (normSq_nonneg (v : ℂ)) hm.ne').mp
    (by rw [← map_pow,← map_pow,h2])
  have ey : y = (u : ℂ)+v-x := by linear_combination sum
  rw [normSq_ofReal,normSq_apply] at e1
  rw [ey,normSq_ofReal,normSq_apply] at e2
  simp only [sub_re,add_re,ofReal_re,sub_im,add_im,ofReal_im] at e2
  have h : (u+v)*(x.re-u) = 0 := by linear_combination (e1-e2)/2
  have hr : x.re = u := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ne)
  rw [hr] at e1
  have hi : x.im = 0 := by nlinarith
  have e : x = u := Complex.ext hr hi
  exact ⟨e,by rw [ey,e]; ring⟩

theorem rigid_product {u v : ℝ} {x y : ℂ} {m : ℕ} (hm : 0 < m) (ne : u+v ≠ 0)
    (sum : x+y = (u : ℂ)+v) (h1 : x^m+y^m = (u : ℂ)^m+(v : ℂ)^m)
    (h2 : (x*y)^m = ((u : ℂ)*v)^m) :
    x*y = (u : ℂ)*v := by
  rw [mul_pow,mul_pow] at h2
  have h : (x^m-(u : ℂ)^m)*(x^m-(v : ℂ)^m) = 0 := by
    linear_combination x^m*h1 - h2
  rcases mul_eq_zero.mp h with e | e
  · have e' := sub_eq_zero.mp e
    obtain ⟨p,q⟩ := rigid hm ne sum e' (by rw [e'] at h1; exact add_left_cancel h1)
    rw [p,q]
  · have e' := sub_eq_zero.mp e
    have l : y^m = (u : ℂ)^m := by rw [e',add_comm] at h1; exact add_right_cancel h1
    obtain ⟨p,q⟩ := rigid hm ne (show y+x = (u : ℂ)+v by rwa [add_comm]) l e'
    rw [q,p,mul_comm]

theorem fixed_int {u v : ℝ} {m : ℕ} {s p z : ℤ}
    (hm : 0 < m) (hu : IsIntegral ℤ (u : ℂ)) (hv : IsIntegral ℤ (v : ℂ))
    (ne : u+v ≠ 0) (sum : u+v = (z : ℝ))
    (h1 : u^m+v^m = (s : ℝ)) (h2 : (u*v)^m = (p : ℝ)) :
    ∃ w : ℤ, u*v = w := by
  let L := algebraicClosure ℚ ℂ
  let a : L := ⟨u, mem_algebraicClosure_iff'.mpr hu.tower_top⟩
  let b : L := ⟨v, mem_algebraicClosure_iff'.mpr hv.tower_top⟩
  have e0 : a+b = (z : L) := by
    apply L.val.injective
    rw [map_add,map_intCast]
    change (u : ℂ)+v = z
    exact_mod_cast sum
  have e1 : a^m+b^m = (s : L) := by
    apply L.val.injective
    rw [map_add,map_pow,map_pow,map_intCast]
    change (u : ℂ)^m+(v : ℂ)^m = s
    exact_mod_cast h1
  have e2 : (a*b)^m = (p : L) := by
    apply L.val.injective
    rw [map_pow,map_mul,map_intCast]
    change ((u : ℂ)*v)^m = p
    exact_mod_cast h2
  have : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have hr : a*b ∈ Set.range (algebraMap ℚ L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    apply L.val.injective
    rw [map_mul,map_mul,map_mul]
    apply rigid_product (u := u) (v := v) hm ne
    · change _ = L.val a + L.val b
      rw [← map_add,← map_add,← map_add,e0,map_intCast]
      rfl
    · change _ = L.val a ^ m + L.val b ^ m
      simp only [← map_pow,← map_add,e1,map_intCast]
    · change _ = (L.val a * L.val b)^m
      simp only [← map_mul,← map_pow,e2,map_intCast]
  obtain ⟨r,er⟩ := hr
  have cr : (r : ℂ) = (u : ℂ)*v := by
    have eq := congrArg L.val er
    rw [map_mul, L.val.commutes] at eq
    exact eq
  have ir : IsIntegral ℤ r := isIntegral_ratCast_iff.mp (cr.symm ▸ hu.mul hv : IsIntegral ℤ (r : ℂ))
  have : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp ir
  have ew : (w : ℚ) = r := hw
  rw [← ew] at cr
  exact ⟨w,by exact_mod_cast cr.symm⟩

end Radical

import MixedUniqueness
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

namespace Mixed
open Polynomial Complex
open scoped ComplexConjugate

noncomputable def tri (l m : ℕ) (A : ℤ) : ℤ[X] := X^(m+l) - (C A*X^l+1)

variable {l m n : ℕ} {z : ℂ} {A B : ℤ}

theorem monic_tri (hm : 0 < m) : (tri l m A).Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt (degree_add_le _ _)
  exact max_lt (lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast
    (show l < m+l by omega))) (by rw [degree_one]; exact_mod_cast (show 0 < m+l by omega))

theorem zero_tri (hl : 0 < l) : (eval 0 (tri l m A)) = -1 := by
  simp [tri,zero_pow hl.ne', zero_pow (by omega : m+l ≠ 0)]

theorem root_tri (hl : 0 < l) : aeval z (tri l m A) = 0 ↔
    z ≠ 0 ∧ z^m-(z^l)⁻¹ = ((A:ℝ):ℂ) := by
  simp only [tri,map_sub,map_pow,aeval_X,map_add,map_mul,map_one,aeval_C,
    algebraMap_int_eq,Int.coe_castRingHom,ofReal_intCast,pow_add]
  by_cases h : z = 0
  · simp [h,hl.ne']
  have p := pow_ne_zero l h
  rw [and_iff_right h,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  field_simp
  constructor <;> intro e <;> linear_combination e

theorem prod_one (hl : 0 < l) (hm : 0 < m) (e : aeval z (tri l m A) = 0) :
    normSq ((minpoly ℤ z).aroots ℂ).prod = 1 := by
  have hi : IsIntegral ℤ z := ⟨_,monic_tri hm,e⟩
  have : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have dv := minpoly.isIntegrallyClosed_dvd hi e
  have u : IsUnit ((minpoly ℤ z).coeff 0) := by
    rw [coeff_zero_eq_eval_zero]
    apply isUnit_of_dvd_unit ((evalRingHom 0).map_dvd dv)
    change IsUnit (eval 0 (tri l m A))
    rw [zero_tri hl]
    exact isUnit_one.neg
  have g := (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic
    ((minpoly.monic hi).map (algebraMap ℤ ℂ))
  rw [coeff_map] at g
  rw [aroots_def]
  have p := congrArg normSq g
  rcases Int.isUnit_iff.mp u with h|h <;> simp [h] at p <;> exact p.symm

theorem roots_distinct (hi : IsIntegral ℤ z) : ((minpoly ℤ z).aroots ℂ).Nodup := by
  have : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  have h : IsIntegral ℚ z := hi.tower_top
  rw [aroots_def,IsScalarTower.algebraMap_eq ℤ ℚ ℂ,← Polynomial.map_map,
    ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi]
  exact nodup_roots (minpoly.irreducible h).separable.map

theorem both {S : Multiset ℂ} (ne : S ≠ 0) (p : normSq S.prod = 1)
    (hn : ∀ t ∈ S, normSq t ≠ 1) :
    (∃ t ∈ S, normSq t < 1) ∧ (∃ t ∈ S, 1 < normSq t) := by
  constructor
  · by_contra! h
    have aux (M : Multiset ℂ) (a : ∀ t ∈ M, 1 < normSq t) : 1 ≤ normSq M.prod := by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons v M ih =>
        rw [Multiset.prod_cons,map_mul]
        exact one_le_mul_of_one_le_of_one_le (a v (Multiset.mem_cons_self ..)).le
          (ih fun t ht => a _ (Multiset.mem_cons_of_mem ht))
    obtain ⟨v,hv⟩ := Multiset.exists_mem_of_ne_zero ne
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hv
    have u : ∀ t ∈ v ::ₘ M, 1 < normSq t := fun t ht => (h t ht).lt_of_ne (hn t ht).symm
    rw [Multiset.prod_cons,map_mul] at p
    exact (one_lt_mul_of_lt_of_le (u v hv) (aux M fun t ht =>
      u _ (Multiset.mem_cons_of_mem ht))).ne p.symm
  · by_contra! h
    have aux (M : Multiset ℂ) (a : ∀ t ∈ M, normSq t ≤ 1) : normSq M.prod ≤ 1 := by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons v M ih =>
        rw [Multiset.prod_cons,map_mul]
        apply le_trans (mul_le_mul_of_nonneg_left
          (ih fun t ht => a _ (Multiset.mem_cons_of_mem ht)) (normSq_nonneg v))
        rw [mul_one]
        exact a v (Multiset.mem_cons_self ..)
    obtain ⟨v,hv⟩ := Multiset.exists_mem_of_ne_zero ne
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hv
    rw [Multiset.prod_cons,map_mul] at p
    have b := aux M fun t ht => h _ (Multiset.mem_cons_of_mem ht)
    have k := (h v hv).lt_of_ne (hn v hv)
    have f := mul_le_mul_of_nonneg_left b (normSq_nonneg v)
    rw [mul_one] at f
    exact (f.trans_lt k).ne p

end Mixed

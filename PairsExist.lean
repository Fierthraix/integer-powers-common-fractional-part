import Necessity
namespace Mixed
open Set

theorem realize {m n : ℕ} (h : m < n) : ∃ x : ℝ, 1 < x ∧ x^n-x^m=1 := by
  have a : 1 ≤ (2:ℝ)^n - 2^m := by
    have l := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show m+1 ≤ n from h)
    rw [pow_succ] at l
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m)]
  have c : Continuous (fun x : ℝ => x^n-x^m) := (continuous_id.pow n).sub (continuous_id.pow m)
  obtain ⟨x,hx,g⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) c.continuousOn
    (show (1:ℝ) ∈ Icc (1^n-1^m) (2^n-2^m) from ⟨by simp,a⟩)
  change x^n-x^m=1 at g
  exact ⟨x,lt_of_le_of_ne hx.1 (by rintro rfl; norm_num at g),g⟩

theorem pair_nat {m n : ℕ} (p : 0 < m) (h : m < n) :
    Works {(m:ℤ),(n:ℤ)} := by
  obtain ⟨x,q,g⟩ := realize h
  have e : Int.fract (x^n) = Int.fract (x^m) :=
    Int.fract_eq_fract.mpr ⟨1,by simpa using g⟩
  have w : Int.fract (x^m) ≠ 0 := by
    intro z
    obtain ⟨a,r⟩ := Int.fract_eq_zero_iff.mp z
    have u := one_lt_pow₀ q p.ne'
    have l : 1 < a := by exact_mod_cast (show (1:ℝ) < a by linarith)
    let b := a.toNat
    have v : (b:ℝ) = x^m := by
      rw [← Int.cast_natCast (R:=ℝ),show (b:ℤ)=a from Int.toNat_of_nonneg (by omega)]
      exact r
    have t : (b+1)^m = b^n := by
      have f : ((b:ℝ)+1)^m = (b:ℝ)^n := by
        rw [show (b:ℝ)+1=x^n by linarith,v,← pow_mul,← pow_mul,mul_comm]
      exact_mod_cast f
    have d : b ∣ (b+1)^m := by rw [t]; exact dvd_pow_self _ (by omega)
    have s : b.Coprime (b+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have k := (s.pow_right m).eq_one_of_dvd d
    unfold b at k
    omega
  refine ⟨x,by linarith,_,w,?_⟩
  intro i hi
  rcases hi with rfl|hi
  · simp
  rw [mem_singleton_iff.mp hi,zpow_natCast,e]

theorem pair_mixed {l m : ℕ} (p : 0 < l) (h : 0 < m) : Works {-(l:ℤ),(m:ℤ)} := by
  obtain ⟨x,q,g⟩ := realize (show l < m+l by omega)
  have u := one_lt_pow₀ q p.ne'
  have v : 0 < x^l := by linarith
  have r : x^m-(x^l)⁻¹=1 := by
    rw [pow_add] at g
    field_simp
    linarith
  refine ⟨x,by linarith,(x^l)⁻¹,by positivity,?_⟩
  intro i hi
  rcases hi with rfl|hi
  · rw [zpow_neg,zpow_natCast,small_inv q p]
  rw [mem_singleton_iff.mp hi,zpow_natCast]
  exact Int.fract_eq_iff.mpr ⟨by positivity,inv_lt_one_of_one_lt₀ u,1,by simpa using r⟩

theorem pair_int {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (g : a < b) : Works {a,b} := by
  by_cases h : 0 < a
  · have t := pair_nat (m:=a.toNat) (n:=b.toNat) (by omega) (by omega)
    rwa [Int.toNat_of_nonneg h.le,Int.toNat_of_nonneg (by omega : 0 ≤ b)] at t
  by_cases u : 0 < b
  · have t := pair_mixed (l:=(-a).toNat) (m:=b.toNat) (by omega) (by omega)
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ -a),neg_neg,Int.toNat_of_nonneg u.le] at t
  have t := invert (pair_nat (m:=(-b).toNat) (n:=(-a).toNat) (by omega) (by omega))
  convert t using 1
  ext i
  simp only [reflected,mem_preimage,mem_insert_iff,mem_singleton_iff]
  omega

theorem small_sets {S : Set ℤ} (z : 0 ∉ S) (h : S.encard ≤ 2) : Works S := by
  rcases eq_or_lt_of_le h with u|u
  · obtain ⟨a,b,n,rfl⟩ := encard_eq_two.mp u
    have ha : a ≠ 0 := by rintro rfl; simp at z
    have hb : b ≠ 0 := by rintro rfl; simp at z
    rcases lt_or_gt_of_ne n with l|l
    · exact pair_int ha hb l
    rw [Set.pair_comm]
    exact pair_int hb ha l
  have v : S.encard ≤ 1 := (ENat.lt_add_one_iff (by simp : (1:ℕ∞) ≠ ⊤)).mp u
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · exact ⟨1,one_ne_zero,1,one_ne_zero,by simp⟩
  have p : a ≠ 0 := by rintro rfl; contradiction
  have := le_abs_self a
  have := abs_nonneg a
  obtain ⟨x,hx,r,n,f⟩ := pair_int p (b:=|a|+1) (by omega) (by omega)
  exact ⟨x,hx,r,n,fun i hi => f i (by rw [encard_le_one_iff_subsingleton.mp v hi ha]; simp)⟩

end Mixed

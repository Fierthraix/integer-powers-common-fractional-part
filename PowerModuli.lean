import PowerRatio
import Conjugates

namespace EqualPowers
open Complex
variable {l m n : ℕ} {x y a b t u : ℝ}

theorem norm_eq {z : ℂ} (e : z^m-z^l = (a : ℂ)) :
    normSq z ^ m - normSq z ^ l = a*(a+2*(z^l).re) := by
  rw [← map_pow,← map_pow,sub_eq_iff_eq_add.mp e,normSq_apply,normSq_apply]
  simp only [add_re,add_im,ofReal_re,ofReal_im]
  ring

private theorem interval {k : ℤ} (hk : 0 < k)
    (lo : -1 < (k : ℝ)*(k+t)) (hi : (k : ℝ)*(k+t) ≤ 0) :
    -1 < (k : ℝ)+t ∧ (k : ℝ)+t ≤ 0 := by
  have pos : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have right := nonpos_of_mul_nonpos_right hi (by linarith : 0 < (k : ℝ))
  exact ⟨by nlinarith,right⟩

theorem outside {A B : ℤ} (ha : A ≠ 0) (hb : B ≠ 0) (ab : A ≠ B)
    (hl : 0 < l) (h : l < m) (k : m < n) (hx : 0 ≤ x)
    (e : x^m-x^l = (A : ℝ)*(A+t)) (f : x^n-x^l = (B : ℝ)*(B+t)) : 1 < x := by
  by_contra! small
  have aux (j : ℕ) (hj : l < j) : -1 < x^j-x^l ∧ x^j-x^l ≤ 0 := by
    refine ⟨?_,sub_nonpos.mpr (pow_le_pow_of_le_one hx small hj.le)⟩
    have one : x^l ≤ 1 := pow_le_one₀ hx small
    rcases hx.eq_or_lt with rfl|pos
    · simp [zero_pow hl.ne',zero_pow (by omega : j ≠ 0)]
    · linarith [pow_pos pos j]
  have L := aux m h
  have R := aux n (h.trans k)
  rw [e] at L
  rw [f] at R
  have bound (z : ℤ) (p : z ≠ 0)
      (lo : -1 < (z : ℝ)*(z+t)) (hi : (z : ℝ)*(z+t) ≤ 0) :
      (0 < z ∧ -1 < (z:ℝ)+t ∧ (z:ℝ)+t ≤ 0) ∨
      (z < 0 ∧ 0 ≤ (z:ℝ)+t ∧ (z:ℝ)+t < 1) := by
    rcases lt_or_gt_of_ne p with neg|pos
    · have i := interval (t := -t) (neg_pos.mpr neg) (by push_cast; nlinarith) (by push_cast; nlinarith)
      push_cast at i
      exact .inr ⟨neg,by linarith,by linarith⟩
    · exact .inl ⟨pos,interval pos lo hi⟩
  rcases bound A ha L.1 L.2 with l|l <;> rcases bound B hb R.1 R.2 with r|r
  all_goals
    rcases lt_or_gt_of_ne ab with lt|gt
    · have : (A:ℝ)+1 ≤ B := by exact_mod_cast (show A+1 ≤ B by omega)
      linarith
    · have : (B:ℝ)+1 ≤ A := by exact_mod_cast (show B+1 ≤ A by omega)
      linarith

theorem ratio_eq (ha : a ≠ 0) (hm : l < m) (hx : 1 < x)
    (e : x^m-x^l = a*(a+t)) (f : x^n-x^l = b*(b+t)) :
    (x^n-x^l)/(x^m-x^l) = b/a+b*(b-a)/(x^m-x^l) := by
  apply (div_eq_iff (gap hx hm).ne').mpr
  rw [add_mul,div_mul_cancel₀ _ (gap hx hm).ne',e,f]
  field_simp
  ring

theorem ordered (ha : a ≠ 0) (hm : l < m) (hn : m < n) (hx : 1 < x) (hy : 1 < y)
    (e : x^m-x^l = a*(a+t)) (f : x^n-x^l = b*(b+t))
    (g : y^m-y^l = a*(a+u)) (j : y^n-y^l = b*(b+u)) : y ≤ x := by
  by_contra! lt
  have ex := ratio_eq ha hm hx e f
  have ey := ratio_eq ha hm hy g j
  have cp : 0 < b*(b-a) := by
    by_contra! bad
    have h : 1 < (x^n-x^l)/(x^m-x^l) :=
      (one_lt_div (gap hx hm)).mpr (sub_lt_sub_right (pow_lt_pow_right₀ hx hn) _)
    have big : 1 < b/a := by
      linarith [div_nonpos_of_nonpos_of_nonneg bad (gap hx hm).le]
    have pos : 0 < b/a*(b/a-1)*a^2 :=
      mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_ne_zero ha)
    have id : b/a*(b/a-1)*a^2 = b*(b-a) := by field_simp
    exact bad.not_gt (id ▸ pos)
  have er := ratio_mono hx lt hm hn
  rw [ex,ey] at er
  have d : x^m-x^l < y^m-y^l := by
    have p := pow_lt_pow_left₀ lt (zero_le_one.trans hx.le) (by omega : m-l ≠ 0)
    have q := pow_le_pow_left₀ (zero_le_one.trans hx.le) lt.le l
    have r := gap (l := 0) hx (by omega : 0 < m-l)
    rw [pow_zero] at r
    have u := mul_lt_mul_of_le_of_lt_of_pos_of_nonneg q (sub_lt_sub_right p 1)
      (pow_pos (zero_lt_one.trans hx) l) (r.trans (sub_lt_sub_right p 1)).le
    rw [mul_sub,mul_sub,← pow_add,← pow_add,Nat.add_sub_of_le hm.le,mul_one,mul_one] at u
    exact u
  exact (not_lt_of_ge (add_le_add_right (div_le_div_of_nonneg_left cp.le (gap hx hm) d.le) _)) er

end EqualPowers

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EqualPowers

noncomputable def slope (l k : ℕ) (x : ℝ) := (x^(k+1)-x^l)/(x^k-x^l)

variable {x y : ℝ} {l m n : ℕ}

theorem gap (hx : 1 < x) (hm : l < m) : 0 < x^m-x^l :=
  sub_pos.mpr (pow_lt_pow_right₀ hx hm)

theorem slope_gt (hx : 1 < x) (hm : l < m) : 1 < slope l m x :=
  (one_lt_div (gap hx hm)).mpr (sub_lt_sub_right (pow_lt_pow_right₀ hx m.lt_succ_self) _)

theorem slope_step (hx : 1 < x) (hm : l < m) :
    slope l (m+1) x = 1 + x*(1 - 1/slope l m x) := by
  have a := gap hx hm
  have b := gap hx (Nat.lt_succ_of_lt hm)
  unfold slope
  field_simp
  ring

theorem slope_mono (hx : 1 < x) (xy : x < y) (hm : l < m) : slope l m x < slope l m y := by
  have hy := hx.trans xy
  induction m, hm using Nat.le_induction with
  | base =>
    have f (z : ℝ) (hz : 1 < z) : slope l (l+1) z = z+1 := by
      apply (div_eq_iff (gap hz l.lt_succ_self).ne').mpr
      rw [pow_succ,pow_succ]
      ring
    rw [f x hx,f y hy]
    exact add_lt_add_left xy _
  | succ k hk ih =>
    rw [slope_step hx hk,slope_step hy hk]
    have p := slope_gt hx hk
    have q := one_div_lt_one_div_of_lt (zero_lt_one.trans p) ih
    have pos : 0 < 1-1/slope l k x := by
      have e := one_div_lt_one_div_of_lt zero_lt_one p
      rw [div_one] at e
      exact sub_pos.mpr e
    exact add_lt_add_right (mul_lt_mul xy (sub_le_sub_left q.le _) pos (by linarith)) _

theorem ratio_mono (hx : 1 < x) (xy : x < y) (hm : l < m) (hn : m < n) :
    (x^n-x^l)/(x^m-x^l) < (y^n-y^l)/(y^m-y^l) := by
  have hy := hx.trans xy
  induction n, hn using Nat.le_induction with
  | base => exact slope_mono hx xy hm
  | succ k hk ih =>
    have h : l < k := by omega
    have f (z : ℝ) (hz : 1 < z) : (z^(k+1)-z^l)/(z^m-z^l) =
        slope l k z*((z^k-z^l)/(z^m-z^l)) := by
      have p := gap hz h
      have q := gap hz hm
      unfold slope
      field_simp
    rw [f x hx,f y hy]
    exact mul_lt_mul (slope_mono hx xy h) ih.le (div_pos (gap hx h) (gap hx hm))
      (zero_le_one.trans (slope_gt hy h).le)

end EqualPowers

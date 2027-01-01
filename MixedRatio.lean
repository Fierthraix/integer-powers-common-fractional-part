import IntegralDifferences

/-! MSE 4737448. Equation (1) of MixedPowers.md. -/
namespace Mixed
open EqualPowers
noncomputable section
variable {x y a b t u : ℝ} {l m n : ℕ}

def H (j : ℕ) (x : ℝ) := (x^(j+1)-1)/(x^j-1)

theorem denom (hx : 0 < x) (e : x ≠ 1) (hm : 0 < m) : x^m-1 ≠ 0 := by
  intro c
  have z := (pow_right_inj₀ hx e (m := m) (n := 0)).mp (by simpa using sub_eq_zero.mp c)
  exact hm.ne' z

theorem Hrec (hx : 0 < x) (e : x ≠ 1) (hm : 0 < m) : H (m+1) x = 1+x*(1-1/H m x) := by
  have a := denom hx e hm
  have b := denom hx e (Nat.succ_pos m)
  unfold H
  field_simp
  ring

theorem Hone (e : x ≠ 1) : H 1 x = x+1 := by
  apply (div_eq_iff (show x^1-1 ≠ 0 by rw [pow_one]; exact sub_ne_zero.mpr e)).mpr
  ring

theorem Hbig (hx : 0 < x) (e : x ≠ 1) (hm : 0 < m) : 1 < H m x := by
  induction m,hm using Nat.le_induction with
  | base => rw [Hone e]; linarith
  | succ k hk ih =>
    have p := one_div_lt_one_div_of_lt zero_lt_one ih
    rw [div_one] at p
    rw [Hrec hx e hk]
    exact lt_add_of_pos_right _ (mul_pos hx (sub_pos.mpr p))

theorem Hmono (hx : 0 < x) (ex : x ≠ 1) (ey : y ≠ 1) (lt : x < y) (hm : 0 < m) :
    H m x < H m y := by
  induction m,hm using Nat.le_induction with
  | base => rw [Hone ex,Hone ey]; linarith
  | succ k hk ih =>
    have h := Hbig hx ex hk
    have p := one_div_lt_one_div_of_lt zero_lt_one h
    rw [div_one] at p
    rw [Hrec hx ex hk,Hrec (hx.trans lt) ey hk]
    have q := one_div_lt_one_div_of_lt (zero_lt_one.trans h) ih
    exact add_lt_add_right (mul_lt_mul lt (sub_le_sub_left q.le _) (sub_pos.mpr p) (hx.trans lt).le) _

theorem quotient (hx : 0 < x) (ex : x ≠ 1) (hm : 0 < m) (hn : m < n) :
    1 < (x^n-1)/(x^m-1) ∧ ∀ y : ℝ, y ≠ 1 → x < y →
      (x^n-1)/(x^m-1) < (y^n-1)/(y^m-1) := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨Hbig hx ex hm,fun _ e h => Hmono hx ex e h hm⟩
  | succ k hk ih =>
    have h : 0 < k := by omega
    have f (z : ℝ) (hz : 0 < z) (e : z ≠ 1) :
        (z^(k+1)-1)/(z^m-1) = H k z*((z^k-1)/(z^m-1)) := by
      have a := denom hz e h
      have b := denom hz e hm
      unfold H
      field_simp
    rw [f x hx ex]
    constructor
    · exact one_lt_mul_of_le_of_lt (Hbig hx ex h).le ih.1
    · intro y ey lt
      rw [f y (hx.trans lt) ey]
      exact mul_lt_mul (Hmono hx ex ey lt h) (ih.2 y ey lt).le (zero_lt_one.trans ih.1)
        (zero_le_one.trans (Hbig (hx.trans lt) ey h).le)

def G (l k : ℕ) (x : ℝ) := x^k-(x^l)⁻¹

def Rel (l m n : ℕ) (a b x t : ℝ) :=
  G l m x = a*(a+t) ∧ G l n x = b*(b+t)

theorem scale (hx : 0 < x) : G l m x * x^l = x^(m+l)-1 := by
  rw [G,sub_mul,inv_mul_cancel₀ (pow_pos hx l).ne',pow_add]

theorem identity (hx : 0 < x) (ex : x ≠ 1) (ha : a ≠ 0) (hm : 0 < m)
    (h : Rel l m n a b x t) :
    (x^(n+l)-1)/(x^(m+l)-1) = b/a + b*(b-a)/G l m x := by
  have ne : G l m x ≠ 0 := left_ne_zero_of_mul (by rw [scale hx]; exact denom hx ex (by omega))
  rw [← scale hx,← scale hx,mul_div_mul_right _ _ (pow_pos hx l).ne']
  apply (div_eq_iff ne).mpr
  rw [add_mul,div_mul_cancel₀ _ ne,h.1,h.2]
  field_simp
  ring


theorem sign (hx : 1 < x) (ha : a ≠ 0) (hm : 0 < m) (hn : m < n)
    (h : Rel l m n a b x t) : 0 < b*(b-a) := by
  have p := zero_lt_one.trans hx
  have pos : 0 < G l m x := by
    have d := gap (l := 0) hx (show 0 < m+l by omega)
    rw [pow_zero,← scale p] at d
    exact pos_of_mul_pos_left d (pow_pos p l).le
  have f := (quotient (m := m+l) (n := n+l) p hx.ne' (by omega) (by omega)).1
  rw [identity p hx.ne' ha hm h] at f
  by_contra! bad
  have d : 1 < b/a := by linarith [div_nonpos_of_nonpos_of_nonneg bad pos.le]
  have big : 0 < b/a*(b/a-1)*a^2 :=
    mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_ne_zero ha)
  have eq : b/a*(b/a-1)*a^2 = b*(b-a) := by field_simp
  exact bad.not_gt (eq ▸ big)

theorem order (hx : 0 < x) (hy : 0 < y) (ex : x ≠ 1) (ey : y ≠ 1)
    (side : x < 1 ↔ y < 1) (ha : a ≠ 0) (hm : 0 < m) (hn : m < n)
    (c : 0 < b*(b-a)) (h : Rel l m n a b x t) (j : Rel l m n a b y u) : y ≤ x := by
  by_contra! lt
  have k := (quotient (m := m+l) (n := n+l) hx ex (by omega) (by omega)).2 y ey lt
  rw [identity hx ex ha hm h, identity hy ey ha hm j] at k
  have d := lt_of_add_lt_add_left k
  have inc : G l m x < G l m y := by
    unfold G
    have h1 := pow_lt_pow_left₀ lt hx.le hm.ne'
    have h2 := one_div_le_one_div_of_le (pow_pos hx l) (pow_le_pow_left₀ hx.le lt.le l)
    rw [one_div,one_div] at h2
    linarith
  have prod : 0 < G l m y * G l m x := by
    have u : 0 < y^l * x^l := mul_pos (pow_pos hy _) (pow_pos hx _)
    apply pos_of_mul_pos_left _ u.le
    rw [mul_mul_mul_comm,scale hy,scale hx]
    rcases lt_or_gt_of_ne ex with a|a
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (pow_lt_one₀ hy.le (side.mp a) (by omega)))
        (sub_neg.mpr (pow_lt_one₀ hx.le a (by omega)))
    · have b := (lt_of_le_of_ne (le_of_not_gt (mt side.mpr a.not_gt)) ey.symm)
      exact mul_pos (sub_pos.mpr (one_lt_pow₀ b (by omega))) (sub_pos.mpr (one_lt_pow₀ a (by omega)))
  have v := sub_pos.mpr d
  have p := mul_pos v prod
  have ny := left_ne_zero_of_mul prod.ne'
  have nx := right_ne_zero_of_mul prod.ne'
  rw [sub_mul,← mul_assoc,div_mul_cancel₀ _ ny,mul_comm (G l m y),← mul_assoc,
    div_mul_cancel₀ _ nx] at p
  exact (sub_neg.mpr (mul_lt_mul_of_pos_left inc c)).not_gt p

end
end Mixed

import Coordinates
namespace Mixed

variable {x : ℝ} {l m n : ℕ}

theorem inside_quad (s : Signed x) (h : -1 < x) (u : x < -(3/5))
    (e : (-x⁻¹)^2= -x⁻¹+1) (hl : 0 < l)
    (f : Int.fract x = Int.fract ((x^l)⁻¹)) : l=1 := by
  have z : x ≠ 0 := by linarith
  have a : -x⁻¹=1-x := by field_simp at e ⊢; linarith
  obtain ⟨p,q,g,_,w⟩ := quadratic_coords e l
  rw [a] at g
  obtain ⟨t,r⟩ := Int.fract_eq_fract.mp f
  rw [← inv_pow] at r
  rcases Nat.even_or_odd l with d|d
  · have j := d.neg_pow x⁻¹
    rw [a,g] at j
    have v := coordinates s h u (t+p+q) (-1-(q:ℤ)) 0 (by push_cast; linarith) (.inl rfl)
    omega
  have j := d.neg_pow x⁻¹
  rw [a,g] at j
  have v := coordinates s h u (t-p-q) (-1+(q:ℤ)) 0 (by push_cast; linarith) (.inl rfl)
  obtain ⟨k,d⟩ := d
  omega

theorem inside_cube (s : Signed x) (h : -1 < x) (u : x < -(3/5))
    (e : (-x⁻¹)^3= -x⁻¹+1) (f : Int.fract (x^2) = Int.fract ((x^l)⁻¹)) : False := by
  have z : x ≠ 0 := by linarith
  have c : x^3-x^2+1=0 := by field_simp at e; linarith
  have nq : x^2 ≠ x+1 := by
    intro q
    nlinarith [congrArg (x * ·) q]
  have a : -x⁻¹=x^2-x := by field_simp; linarith
  have b : (-x⁻¹)^2=1-x := by field_simp; linarith
  obtain ⟨p,q,r,g⟩ := cubic_coords e l
  rw [b,a] at g
  obtain ⟨t,m⟩ := Int.fract_eq_fract.mp f
  rw [← inv_pow] at m
  rcases Nat.even_or_odd l with d|d
  · have j := d.neg_pow x⁻¹
    rw [a,g] at j
    have v := coordinates s h u (t+p+r) (-(q:ℤ)-r) ((q:ℤ)-1) (by push_cast; linarith) (.inr nq)
    omega
  have j := d.neg_pow x⁻¹
  rw [a,g] at j
  have v := coordinates s h u (t-p-r) ((q:ℤ)+r) (-(q:ℤ)-1) (by push_cast; linarith) (.inr nq)
  omega

theorem inside (s : Signed x) (hx : x ≠ 0) (p : |x| < 1) (hl : 0 < l)
    (hm : 0 < m) (r : m < n) (e : Int.fract (x^m) = Int.fract ((x^l)⁻¹))
    (g : |x^n-x^m|=1) : l=1 ∧ m=1 ∧ n=2 := by
  obtain ⟨v,w⟩ := inner_gap hx p hm r g
  have h := (one_lt_inv₀ (abs_pos.mpr hx)).mpr p
  have a := gap_bound h (Nat.sub_pos_of_lt r) (by omega : n-m<n) w
  have u : x < -(3/5) := by
    have t := a.2
    rw [inv_eq_one_div,div_lt_iff₀ (abs_pos.mpr hx),abs_of_neg v] at t
    linarith
  have b := (abs_lt.mp p).1
  have q := inverse_base (shape s p.ne) b u
  rw [abs_of_neg v,inv_neg] at w h
  have f := gap_pairs h (Nat.sub_pos_of_lt r) (by omega : n-m<n) w
    (show big (-x⁻¹) from q.imp_right Or.inl)
  have z : 0 < x^2 := by positivity
  rcases f with ⟨t,rfl,j⟩|⟨t,rfl,j⟩|⟨t,rfl,j⟩|⟨t,rfl,j⟩
  · have eq : m=1 := by omega
    subst m
    rw [pow_one] at e
    exact ⟨inside_quad s b u j hl e,rfl,rfl⟩
  · have eq : m=2 := by omega
    subst m
    exact (inside_cube s b u j e).elim
  · have eq : m=1 := by omega
    subst m
    rw [pow_one,abs_eq (by norm_num : (0:ℝ)≤1)] at g
    have l1 := pow_lt_one₀ (abs_nonneg x) p (by decide : 5≠0)
    rw [← abs_pow,abs_lt] at l1
    rcases g with g|g <;> nlinarith [show x^5 < 0 from by
      rw [show x^5 = x*(x^2)^2 by ring]; exact mul_neg_of_neg_of_pos v (by positivity)]
  have eq : m=1 := by omega
  subst m
  rw [pow_one,abs_eq (by norm_num : (0:ℝ)≤1)] at g
  have l1 := pow_lt_one₀ (abs_nonneg x) p (by decide : 3≠0)
  rw [← abs_pow,abs_lt] at l1
  rcases g with g|g <;> nlinarith [show x^3 < 0 from by
    rw [show x^3 = x*x^2 by ring]; exact mul_neg_of_neg_of_pos v z]

end Mixed

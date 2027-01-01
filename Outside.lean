import Inside
namespace Mixed
variable {x y : ℝ} {l m n : ℕ}

def list (l m n : ℕ) :=
  (l=1 ∧ m=1 ∧ n=2) ∨ (l=4 ∧ m=1 ∧ n=3) ∨
  (l=9 ∧ m=4 ∧ n=5) ∨ (l=5 ∧ m=2 ∧ n=3)

theorem root_four (e : y^3=y+1) : (y-1)*y^4=1 := by
  linear_combination (y^2-y+1)*e

theorem root_nine (e : y^3=y+1) : (y^4-3)*y^9=1 := by
  linear_combination (y^10+y^8+y^7-2*y^6+2*y^5-y^4+y^2-y+1)*e

theorem root_five (e : y^3=y^2+1) : (y^2-2)*y^5=1 := by
  linear_combination (y^4+y^3-y^2+1)*e

theorem small_inv (p : 1 < y) (hl : 0 < l) : Int.fract ((y^l)⁻¹) = (y^l)⁻¹ :=
  Int.fract_eq_self.mpr ⟨by have := zero_lt_one.trans p; positivity,
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ p hl.ne')⟩

theorem equal_inv (p : 1 < y) (hl : 0 < l) (hk : 0 < n) {z : ℝ}
    (e : Int.fract z = Int.fract ((y^l)⁻¹)) (a : ℤ) (r : (z-a)*y^n=1) : l=n := by
  have q : z-a = (y^n)⁻¹ := by
    have := zero_lt_one.trans p
    field_simp
    linarith
  have f := Int.fract_eq_fract.mpr (show ∃ a : ℤ, z - (y^n)⁻¹ = a from ⟨a,by linarith⟩)
  rw [small_inv p hl] at e
  rw [small_inv p hk] at f
  exact (pow_right_strictMono₀ p).injective (inv_injective (e.symm.trans f))

theorem positive_list (p : 1 < x) (hl : 0 < l) (c : pairs x m n)
    (e : Int.fract (x^m) = Int.fract ((x^l)⁻¹)) : list l m n := by
  rcases c with ⟨rfl,rfl,u⟩|⟨rfl,rfl,u⟩|⟨rfl,rfl,u⟩|⟨rfl,rfl,u⟩
  · exact .inl ⟨equal_inv p hl (by decide : 0<1) e 1 (by norm_num; linarith),rfl,rfl⟩
  · exact .inr (.inl ⟨equal_inv p hl (by decide : 0<4) e 1 (by simpa using root_four u),rfl,rfl⟩)
  · exact .inr (.inr (.inl ⟨equal_inv p hl (by decide : 0<9) e 3
      (by norm_num; exact root_nine u),rfl,rfl⟩))
  exact .inr (.inr (.inr ⟨equal_inv p hl (by decide : 0<5) e 2
    (by norm_num; exact root_five u),rfl,rfl⟩))

theorem neg_fail (p : 1 < y) (e : y^3=y+1) (hl : 0 < l)
    (u : Int.fract (-y) = Int.fract (((-y)^l)⁻¹)) : False := by
  have py := zero_lt_one.trans p
  rcases Nat.even_or_odd l with a|a
  · rw [a.neg_pow] at u
    have f : 2 ≤ l := by obtain ⟨r,t⟩ := a; omega
    obtain ⟨j,t⟩ := Int.fract_eq_fract.mp u
    have c := (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ p.le f)
    have b : (y^2)⁻¹ = 1+y-y^2 := by
      field_simp
      linear_combination (y-1)*e
    have w : (-2:ℝ) < j := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr p.ne')]
    have g : (j:ℝ) < -1 := by linarith [show 0 < (y^l)⁻¹ by positivity]
    have : (-2:ℤ) < j := by exact_mod_cast w
    have : j < -1 := by exact_mod_cast g
    omega
  rw [a.neg_pow,inv_neg] at u
  obtain ⟨j,t⟩ := Int.fract_eq_fract.mp u
  have v := equal_inv p hl (by decide : 0 < 4)
    (Int.fract_eq_fract.mpr (show ∃ q : ℤ, y-(y^l)⁻¹=q from ⟨-j,by push_cast; linarith⟩))
    1 (by simpa using root_four e)
  obtain ⟨r,t⟩ := a
  omega

theorem negative_list (p : 1 < y) (hl : 0 < l) (c : pairs y m n)
    (e : Int.fract ((-y)^m) = Int.fract (((-y)^l)⁻¹))
    (g : |(-y)^n-(-y)^m|=1) : False := by
  rw [abs_eq (by norm_num : (0:ℝ)≤1)] at g
  have a (i : ℕ) (hi : 0 < i) := one_lt_pow₀ p hi.ne'
  rcases c with ⟨rfl,rfl,u⟩|⟨rfl,rfl,u⟩|⟨rfl,rfl,u⟩|⟨rfl,rfl,u⟩
  · rcases g with g|g <;> linarith [a 2 (by decide)]
  · rw [pow_one] at e
    exact neg_fail p u hl e
  · rcases g with g|g <;> linarith [a 4 (by decide),a 5 (by decide)]
  rcases g with g|g <;> linarith [a 2 (by decide),a 3 (by decide)]

end Mixed

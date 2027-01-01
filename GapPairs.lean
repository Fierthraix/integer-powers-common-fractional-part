import Candidates
namespace Mixed
variable {y x : ℝ} {k m n : ℕ}

theorem gap_bound (p : 1 < y) (pk : 0 < k) (l : k < n) (g : y^n-y^k=1) :
    y^2 ≤ y+1 ∧ y < 5/3 := by
  have h := pow_le_pow_right₀ p.le (show k+1 ≤ n from l)
  rw [pow_succ] at h
  have u : y ≤ y^k := by simpa using (pow_le_pow_right₀ p.le (show 1 ≤ k from pk))
  have q : y^2 ≤ y+1 := by nlinarith
  exact ⟨q,by nlinarith⟩

theorem consecutive_gap (p : 1 < y) (l : 0 < k) (hn : k < n) (g : y^n-y^k=1)
    (u : y+1 ≤ y^3) :
    n=k+1 ∨ (k=1 ∧ n=3 ∧ y^3=y+1) := by
  by_cases h : n=k+1
  · exact Or.inl h
  have a := pow_le_pow_right₀ p.le (show k+2 ≤ n by omega)
  rw [pow_add] at a
  have v : y ≤ y^k := by simpa using (pow_le_pow_right₀ p.le (show 1 ≤ k from l))
  have z : 0 < y^2-1 := by nlinarith
  have r : y^k ≤ y := by
    apply le_of_mul_le_mul_right _ z
    nlinarith
  have t := (pow_right_strictMono₀ p).injective (show y^k=y^1 by rw [pow_one]; linarith)
  subst k
  rw [pow_one] at g
  have q := pow_le_pow_right₀ p.le (show 3 ≤ n by omega)
  have u1 : y^n=y^3 := by linarith
  exact Or.inr ⟨rfl,(pow_right_strictMono₀ p).injective u1,by linarith⟩

theorem identify (p : 1 < y) {r : ℕ} (g : y^(k+1)-y^k=1) (e : y^r*(y-1)=1) : k = r := by
  rw [pow_succ] at g
  exact (pow_right_strictMono₀ p).injective (mul_right_cancel₀ (sub_ne_zero.mpr p.ne')
    (by linarith : y^k*(y-1)=y^r*(y-1)))

def pairs (y : ℝ) (k n : ℕ) :=
  (k=1 ∧ n=2 ∧ y^2=y+1) ∨ (k=1 ∧ n=3 ∧ y^3=y+1) ∨
  (k=4 ∧ n=5 ∧ y^3=y+1) ∨ (k=2 ∧ n=3 ∧ y^3=y^2+1)

theorem gap_pairs (p : 1 < y) (pk : 0 < k) (l : k < n) (g : y^n-y^k=1)
    (b : big y) : pairs y k n := by
  have u : y+1 ≤ y^3 := by
    rcases b with e|e|e
    · nlinarith [congrArg (y * ·) e]
    · exact e.ge
    · nlinarith
  rcases consecutive_gap p pk l g u with a|a
  · subst n
    rcases b with e|e|e
    · have t := identify p (r:=1) g (by rw [pow_one]; linarith)
      subst k; exact .inl ⟨rfl,rfl,e⟩
    · have t := identify p (r:=4) g (by linear_combination (y^2-y+1)*e)
      subst k; exact .inr (.inr (.inl ⟨rfl,rfl,e⟩))
    · have t := identify p (r:=2) g (by linarith)
      subst k; exact .inr (.inr (.inr ⟨rfl,rfl,e⟩))
  exact .inr (.inl a)

theorem outer_gap (p : 1 < |x|) (hm : 0 < m) (l : m < n) (g : |x^n-x^m|=1) :
    |x|^n-|x|^m=1 := by
  have a := pow_lt_pow_right₀ p l
  have b := one_lt_pow₀ p hm.ne'
  rw [← abs_pow,← abs_pow] at a ⊢
  rw [← abs_pow] at b
  rw [abs_eq (by norm_num : (0:ℝ)≤1)] at g
  rcases g with g|g <;> simp only [abs_eq_max_neg,max_def] at a b ⊢ <;> split_ifs at * <;> linarith

theorem inner_gap (hx : x ≠ 0) (p : |x| < 1) (hm : 0 < m) (l : m < n) (g : |x^n-x^m|=1) :
    x < 0 ∧ |x|⁻¹ ^ n - |x|⁻¹ ^ (n-m) = 1 := by
  have z := abs_pos.mpr hx
  have a := pow_lt_one₀ z.le p hm.ne'
  have b := pow_lt_one₀ z.le p (hm.trans l).ne'
  rw [← abs_pow] at a b
  have e : |x|^m+|x|^n = 1 := by
    rw [← abs_pow,← abs_pow]
    rw [abs_eq (by norm_num : (0:ℝ)≤1)] at g
    rcases g with g|g <;> simp only [abs_eq_max_neg,max_def] at a b ⊢ <;> split_ifs at * <;> linarith
  constructor
  · by_contra! h
    rw [abs_of_nonneg (pow_nonneg h m)] at a
    rw [abs_of_nonneg (pow_nonneg h n)] at b
    rw [abs_eq (by norm_num : (0:ℝ)≤1)] at g
    rcases g with g|g <;> linarith [pow_nonneg h m,pow_nonneg h n]
  rw [inv_pow,inv_pow]
  apply mul_left_cancel₀ (pow_ne_zero n z.ne')
  rw [mul_sub,mul_inv_cancel₀ (pow_ne_zero n z.ne'),mul_one]
  have u : |x|^n * (|x|^(n-m))⁻¹ = |x|^m := by
    rw [← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ z.ne'),← pow_add,Nat.add_sub_of_le l.le]
  linarith

end Mixed

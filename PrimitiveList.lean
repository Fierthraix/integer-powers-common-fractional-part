import Outside
namespace Mixed
variable {x : ℝ} {l m n : ℕ}

theorem primitive_list (hl : 0 < l) (hm : 0 < m) (hn : m < n)
    (g : Nat.gcd l (Nat.gcd m n) = 1) (hx : x ≠ 0)
    (e : Int.fract (x^m) = Int.fract ((x^l)⁻¹))
    (d : Int.fract (x^n) = Int.fract ((x^l)⁻¹))
    (nz : Int.fract (x^m) ≠ 0) : list l m n := by
  obtain ⟨s,q⟩ := signature hl hm hn g hx e d nz
  have ne : |x| ≠ 1 := by
    intro he
    apply nz
    rcases eq_or_eq_neg_of_abs_eq (by simpa using he : |x| = |(1:ℝ)|) with rfl|rfl
    · simp
    · have t := Int.fract_intCast (R := ℝ) ((-1:ℤ)^m)
      push_cast at t
      exact t
  rcases lt_or_gt_of_ne ne with a|a
  · exact .inl (inside s hx a hl hm hn e q)
  have w := outer_gap a hm hn q
  have b := (gap_bound a hm hn w).2
  have f := shape s ne
  rcases lt_or_gt_of_ne hx with l|l
  · rw [abs_of_neg l] at a b w
    have j := negative_base f (by linarith) (by linarith)
    have p := gap_pairs a hm hn w (show big (-x) from j.imp_right Or.inl)
    exact (negative_list a hl p (by simpa using e) (by simpa using q)).elim
  rw [abs_of_pos l] at a b w
  exact positive_list a hl (gap_pairs a hm hn w (positive_base f a (by linarith))) e

def scaled (l m n : ℕ) := ∃ d : ℕ, 0 < d ∧
  ((l=d ∧ m=d ∧ n=2*d) ∨ (l=4*d ∧ m=d ∧ n=3*d) ∨
    (l=9*d ∧ m=4*d ∧ n=5*d) ∨ (l=5*d ∧ m=2*d ∧ n=3*d))

theorem scaled_list (hl : 0 < l) (hm : 0 < m) (hn : m < n) (hx : x ≠ 0)
    (e : Int.fract (x^m) = Int.fract ((x^l)⁻¹))
    (d : Int.fract (x^n) = Int.fract ((x^l)⁻¹))
    (nz : Int.fract (x^m) ≠ 0) : scaled l m n := by
  let q := Nat.gcd l (Nat.gcd m n)
  have p : 0 < q := Nat.gcd_pos_of_pos_left _ hl
  have dl : q ∣ l := Nat.gcd_dvd_left _ _
  have dv : q ∣ Nat.gcd m n := Nat.gcd_dvd_right _ _
  have dm := dv.trans (Nat.gcd_dvd_left m n)
  have dn := dv.trans (Nat.gcd_dvd_right m n)
  have g : Nat.gcd (l/q) (Nat.gcd (m/q) (n/q)) = 1 := by
    rw [Nat.gcd_div dm dn,Nat.gcd_div dl dv]
    exact Nat.div_self p
  have a : 0 < l/q := Nat.div_pos (Nat.le_of_dvd hl dl) p
  have b : 0 < m/q := Nat.div_pos (Nat.le_of_dvd hm dm) p
  have c : m/q < n/q := (Nat.mul_lt_mul_left p).mp (by rw [Nat.mul_div_cancel' dm,Nat.mul_div_cancel' dn]; exact hn)
  have w := primitive_list a b c g (pow_ne_zero q hx)
    (by rwa [← pow_mul,← pow_mul,Nat.mul_div_cancel' dm,Nat.mul_div_cancel' dl])
    (by rwa [← pow_mul,← pow_mul,Nat.mul_div_cancel' dn,Nat.mul_div_cancel' dl])
    (by rwa [← pow_mul,Nat.mul_div_cancel' dm])
  refine ⟨q,p,?_⟩
  have u := Nat.mul_div_cancel' dl
  have v := Nat.mul_div_cancel' dm
  have r := Nat.mul_div_cancel' dn
  rcases w with ⟨x1,x2,x3⟩|⟨x1,x2,x3⟩|⟨x1,x2,x3⟩|⟨x1,x2,x3⟩ <;>
    rw [x1] at u <;> rw [x2] at v <;> rw [x3] at r <;> omega

end Mixed

import Classification
namespace Mixed
variable {x : ℝ} {l m n : ℕ}

theorem primitive_base (hl : 0 < l) (hm : 0 < m) (hn : m < n)
    (g : Nat.gcd l (Nat.gcd m n) = 1) (hx : x ≠ 0)
    (e : Int.fract (x^m) = Int.fract ((x^l)⁻¹))
    (d : Int.fract (x^n) = Int.fract ((x^l)⁻¹))
    (nz : Int.fract (x^m) ≠ 0) :
    (m=1 ∧ n=2 ∧ x^2=x+1) ∨
    (1 < x ∧ (((m=1 ∧ n=3) ∨ (m=4 ∧ n=5)) ∧ x^3=x+1 ∨
      m=2 ∧ n=3 ∧ x^3=x^2+1)) := by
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
  · obtain ⟨_,rfl,rfl⟩ := inside s hx a hl hm hn e q
    have t := (inner_gap hx a hm hn q).1
    rw [pow_one,abs_of_pos (by nlinarith : 0 < x^2-x)] at q
    exact Or.inl ⟨rfl,rfl,by linarith⟩
  have w := outer_gap a hm hn q
  have b := (gap_bound a hm hn w).2
  have f := shape s ne
  rcases lt_or_gt_of_ne hx with l|l
  · rw [abs_of_neg l] at a b w
    have j := negative_base f (by linarith) (by linarith)
    have p := gap_pairs a hm hn w (show big (-x) from j.imp_right Or.inl)
    exact (negative_list a hl p (by simpa using e) (by simpa using q)).elim
  rw [abs_of_pos l] at a b w
  rcases gap_pairs a hm hn w (positive_base f a (by linarith)) with u|u|u|u
  · exact .inl u
  · exact .inr ⟨a,.inl ⟨.inl ⟨u.1,u.2.1⟩,u.2.2⟩⟩
  · exact .inr ⟨a,.inl ⟨.inr ⟨u.1,u.2.1⟩,u.2.2⟩⟩
  exact .inr ⟨a,.inr u⟩

def Common (x : ℝ) (S : Set ℤ) :=
  x ≠ 0 ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ i ∈ S, Int.fract (x^i) = r

def Catalogue (x : ℝ) (S : Set ℤ) := ∃ d : ℤ, d ≠ 0 ∧
  ((S={-d,d,2*d} ∧ (x^d)^2=x^d+1) ∨
   ((S={-4*d,d,3*d} ∨ S={-9*d,4*d,5*d}) ∧ 1 < x^d ∧ (x^d)^3=x^d+1) ∨
   (S={-5*d,2*d,3*d} ∧ 1 < x^d ∧ (x^d)^3=(x^d)^2+1))

theorem fixed_base {d : ℤ} (hl : 0 < l) (hm : 0 < m) (hn : m < n)
    (g : Nat.gcd l (Nat.gcd m n) = 1)
    (h : Common x {-(l:ℤ)*d,(m:ℤ)*d,(n:ℤ)*d}) :
    (m=1 ∧ n=2 ∧ (x^d)^2=x^d+1) ∨
    (1 < x^d ∧ (((m=1 ∧ n=3) ∨ (m=4 ∧ n=5)) ∧ (x^d)^3=x^d+1 ∨
      m=2 ∧ n=3 ∧ (x^d)^3=(x^d)^2+1)) := by
  obtain ⟨p,r,q,t⟩ := h
  have a := t (-(l:ℤ)*d) (by simp)
  have b := t ((m:ℤ)*d) (by simp)
  have c := t ((n:ℤ)*d) (by simp)
  rw [mul_comm,zpow_mul,zpow_neg,zpow_natCast] at a
  rw [mul_comm,zpow_mul,zpow_natCast] at b c
  exact primitive_base hl hm hn g (zpow_ne_zero _ p) (b.trans a.symm) (c.trans a.symm)
    (by rw [b]; exact q)

end Mixed

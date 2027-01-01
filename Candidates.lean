import Shape
namespace Mixed

def big (y : ℝ) := y^2 = y+1 ∨ y^3 = y+1 ∨ y^3 = y^2+1
def two (y : ℝ) := y^2 = y+1 ∨ y^3 = y+1

theorem nonpos_sign {x : ℝ} {a : ℤ} (h : x < 0) (e : 0 ≤ x*(a:ℝ)) : a ≤ 0 := by
  by_contra! p
  exact e.not_gt (mul_neg_of_neg_of_pos h (by exact_mod_cast p))

theorem nonneg_sign {x : ℝ} {a : ℤ} (h : 0 < x) (e : 0 ≤ x*(a:ℝ)) : 0 ≤ a := by
  by_contra! p
  exact e.not_gt (mul_neg_of_pos_of_neg h (by exact_mod_cast p))

theorem quadratics {a c : ℤ} {x : ℝ} (u : c = 1 ∨ c = -1)
    (v : 1+a+c = 1 ∨ 1+a+c = -1) (h : x^2+a*x+c=0)
    (l : -2 < x) (r : x < 2) (g : x < -(3/5) ∨ 1 < x) :
    x^2 = x+1 ∨ (x < -1 ∧ x^2 = -x+1) := by
  rcases show (c=1 ∧ a= -1) ∨ (c=1 ∧ a= -3) ∨ (c= -1 ∧ a=1) ∨ (c= -1 ∧ a= -1)
      by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals norm_num at h
  · nlinarith [sq_nonneg (x-1/2)]
  · rcases g with q|q <;> nlinarith
  · right
    exact ⟨by rcases g with q|q <;> nlinarith,by linarith⟩
  left; linarith

theorem positive_base {x : ℝ} (s : Shape x) (h : 1 < x) (u : x < 2) : big x := by
  rcases s with ⟨a,c,v,w,e⟩|⟨a,b,c,z,v,w,e,l,m,r⟩
  · rcases quadratics v w e (by linarith) u (.inr h) with q|q
    · exact .inl q
    linarith [q.1]
  have c1 := nonpos_sign (by linarith : -x < 0) l
  have c2 := nonpos_sign (by linarith : 1-x < 0) m
  have c3 := nonpos_sign (by linarith : -1-x < 0) r
  rcases show (a=0 ∧ b= -1 ∧ c= -1) ∨ (a= -1 ∧ b=0 ∧ c= -1) by omega with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · norm_num at e; exact .inr (.inl (by linarith))
  norm_num at e; exact .inr (.inr (by linarith))

theorem negative_base {x : ℝ} (s : Shape x) (h : x < -1) (u : -2 < x) : two (-x) := by
  rcases s with ⟨a,c,v,w,e⟩|⟨a,b,c,z,v,w,e,l,m,r⟩
  · rcases quadratics v w e u (by linarith) (.inl (by linarith)) with q|q
    · nlinarith
    exact .inl (by linarith [q.2])
  have c1 := nonneg_sign (by linarith : 0 < -x) l
  have c2 := nonneg_sign (by linarith : 0 < 1-x) m
  have c3 := nonneg_sign (by linarith : 0 < -1-x) r
  rcases show (a=0 ∧ b= -1 ∧ c=1) ∨ (a=1 ∧ b= -2 ∧ c=1) by omega with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · norm_num at e; exact .inr (by linarith)
  norm_num at e
  nlinarith [mul_pos (show 0 < x+2 by linarith) (show 0 < x^2-x by nlinarith)]

theorem inverse_base {x : ℝ} (s : Shape x) (h : -1 < x) (u : x < -(3/5)) : two (-x⁻¹) := by
  have nz : x ≠ 0 := by linarith
  rcases s with ⟨a,c,v,w,e⟩|⟨a,b,c,z,v,w,e,l,m,r⟩
  · rcases quadratics v w e (by linarith) (by linarith) (.inl u) with q|q
    · left; field_simp; linarith
    linarith [q.1]
  have c1 := nonneg_sign (by linarith : 0 < -x) l
  have c2 := nonneg_sign (by linarith : 0 < 1-x) m
  have c3 := nonpos_sign (by linarith : -1-x < 0) r
  rcases show (a= -1 ∧ b=0 ∧ c=1) ∨ (a= -2 ∧ b=1 ∧ c=1) by omega with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · norm_num at e; right; field_simp; linarith
  norm_num at e
  nlinarith [mul_neg_of_neg_of_pos (show x < 0 by linarith) (show 0 < x^2 by positivity)]

end Mixed

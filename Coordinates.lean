import GapPairs
namespace Mixed
open Complex Polynomial
variable {x : ℝ}

theorem degree_inside (s : Signed x) (h : -1 < x) (u : x < -(3/5)) :
    2 ≤ (minpoly ℤ (x:ℂ)).natDegree ∧
    ((minpoly ℤ (x:ℂ)).natDegree = 2 → x^2 = x+1) := by
  obtain ⟨P,o,m,d,_,e,c,v,_,_⟩ := s
  rw [← o]
  have lead := m.coeff_natDegree
  have t : ∑ i ∈ Finset.range (P.natDegree+1), (P.coeff i:ℝ)*x^i = 0 := by
    apply ofReal_injective
    rw [aeval_eq_sum_range] at e
    simpa [zsmul_eq_mul] using e
  rw [← coeff_zero_eq_eval_zero] at c
  rw [eval_eq_sum_range] at v
  constructor
  · by_contra! w
    have g : P.natDegree = 1 := by omega
    rw [g] at lead
    norm_num [g,Finset.sum_range_succ,lead] at t
    rcases c with a|a <;> rw [a] at t <;> norm_num at t <;> linarith
  intro g
  rw [g] at lead
  norm_num [g,Finset.sum_range_succ,lead] at t v
  rcases quadratics (a:=P.coeff 1) (x:=x) c (by omega) (by linarith)
      (by linarith) (by linarith) (.inl u) with q|q
  · exact q
  linarith [q.1]

theorem coordinates (s : Signed x) (h : -1 < x) (u : x < -(3/5))
    (a b c : ℤ) (f : (a:ℝ)+b*x+c*x^2=0) (e : c = 0 ∨ x^2 ≠ x+1) :
    b = 0 ∧ c = 0 := by
  obtain ⟨l,r⟩ := degree_inside s h u
  obtain ⟨P,_,m,_,_,q,_⟩ := s
  have hi : IsIntegral ℤ (x:ℂ) := ⟨P,m,q⟩
  have : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  let Q : ℤ[X] := C a + C b*X^1 + C c*X^2
  have w : aeval (x:ℂ) Q = 0 := by
    simp only [Q,map_add,map_pow,map_mul,aeval_X,aeval_C,algebraMap_int_eq,Int.coe_castRingHom,pow_one]
    exact_mod_cast f
  have d : Q = 0 := by
    by_contra nz
    have g := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hi w) nz
    have a1 : (C a + C b*X^1).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (natDegree_C_mul_X_pow_le _ _)
    rcases e with j|j
    · have a2 : Q.natDegree ≤ 1 := by simpa [Q,j] using a1
      omega
    have a2 : Q.natDegree ≤ 2 :=
      natDegree_add_le_of_degree_le (a1.trans (by decide)) (natDegree_C_mul_X_pow_le _ _)
    exact j (r (by omega))
  have v := congrArg (fun T : ℤ[X] => T.coeff 1) d
  have k := congrArg (fun T : ℤ[X] => T.coeff 2) d
  simp only [Q,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at v k
  exact ⟨by simpa using v,by simpa using k⟩

theorem quadratic_coords {y : ℝ} (e : y^2=y+1) (n : ℕ) :
    ∃ a b : ℕ, y^n = a+b*y ∧ (0 < n → 1 ≤ b) ∧ (3 ≤ n → 2 ≤ b) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1,0,by simp,by omega,by omega⟩
  | one => exact ⟨0,1,by simp,by omega,by omega⟩
  | more n i j =>
    obtain ⟨a,b,h,u,_⟩ := i
    obtain ⟨c,d,g,v,_⟩ := j
    refine ⟨a+c,b+d,?_,by omega,by omega⟩
    rw [pow_add,e,mul_add,mul_one,← pow_succ,g,h]
    push_cast
    ring

theorem cubic_coords {y : ℝ} (e : y^3=y+1) (n : ℕ) :
    ∃ a b c : ℕ, y^n = a+b*y+c*y^2 := by
  induction n with
  | zero => exact ⟨1,0,0,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,c,h⟩ := ih
    refine ⟨c,a+c,b,?_⟩
    rw [pow_succ,h]
    push_cast
    linear_combination (c:ℝ)*e

end Mixed

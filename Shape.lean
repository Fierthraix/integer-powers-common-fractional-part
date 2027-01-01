import Signature
namespace Mixed
open Polynomial Complex
variable {x : ℝ}

def Shape (x : ℝ) :=
  (∃ a c : ℤ, (c = 1 ∨ c = -1) ∧ (1+a+c = 1 ∨ 1+a+c = -1) ∧
    x^2+a*x+c=0) ∨
  (∃ a b c : ℤ, (c = 1 ∨ c = -1) ∧ (1+a+b+c = 1 ∨ 1+a+b+c = -1) ∧
    (-1+a-b+c = 1 ∨ -1+a-b+c = -1 ∨ -1+a-b+c = 3 ∨ -1+a-b+c = -3) ∧
    x^3+a*x^2+b*x+c=0 ∧
    0 ≤ -x*(c:ℝ) ∧ 0 ≤ (1-x)*(((1+a+b+c:ℤ):ℝ)) ∧
    0 ≤ (-1-x)*(((-1+a-b+c:ℤ):ℝ)))

theorem shape (h : Signed x) (ne : |x| ≠ 1) : Shape x := by
  obtain ⟨P,_,m,d,D,e,c,u,v,s⟩ := h
  have lead := m.coeff_natDegree
  have t : ∑ i ∈ Finset.range (P.natDegree+1), (P.coeff i:ℝ)*x^i = 0 := by
    apply ofReal_injective
    rw [aeval_eq_sum_range] at e
    simpa [zsmul_eq_mul] using e
  rw [← coeff_zero_eq_eval_zero] at c
  rw [eval_eq_sum_range] at u v
  rcases show P.natDegree = 1 ∨ P.natDegree = 2 ∨ P.natDegree = 3 by omega with g|g|g
  · rw [g] at lead
    norm_num [g,Finset.sum_range_succ,lead] at t
    rcases c with a|a <;> rw [a] at t <;> norm_num at t
    · exact (ne (by rw [show x = -1 by linarith]; norm_num)).elim
    exact (ne (by rw [show x = 1 by linarith]; norm_num)).elim
  · rw [g] at lead
    norm_num [g,Finset.sum_range_succ,lead] at t u
    exact Or.inl ⟨P.coeff 1,P.coeff 0,c,by omega,by linarith⟩
  rw [g] at lead
  have a := s g 0
  have b := s g 1
  have r := s g (-1)
  rw [eval_eq_sum_range] at a b r
  norm_num [g,Finset.sum_range_succ,lead] at t u v a b r
  refine Or.inr ⟨P.coeff 2,P.coeff 1,P.coeff 0,c,by omega,by omega,by linarith,?_,?_,?_⟩
  all_goals push_cast; linarith

end Mixed

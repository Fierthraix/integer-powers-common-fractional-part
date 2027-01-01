import ThreePowers

namespace EqualPowers

def ForcesIntegral (m n : ℕ) : Prop :=
  ∀ x : ℝ, (∃ A : ℤ, x^m-x = (A:ℝ)) → (∃ B : ℤ, x^n-x = (B:ℝ)) →
    ∃ z : ℤ, x = (z:ℝ)

theorem noninteger (k : ℕ) (hk : 0 < k) : ∃ x : ℝ, 1 < x ∧ x < 2 ∧ ∃ A : ℤ, x^k-x = (A:ℝ) := by
  by_cases h : k = 1
  · exact ⟨3/2,by norm_num,by norm_num,0,by simp [h]⟩
  have p : (2:ℝ)^2 ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
  have c : Continuous (fun x : ℝ => x^k-x) := (continuous_id.pow k).sub continuous_id
  obtain ⟨x,⟨u,v⟩,e⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2)
    c.continuousOn (show (1:ℝ) ∈ Set.Ioo ((1:ℝ)^k-1) ((2:ℝ)^k-2) from
      ⟨by simp,by linarith⟩)
  exact ⟨x,u,v,1,by simpa using e⟩

theorem obstruction (m n k : ℕ) (hk : 0 < k) (hm : m = 1 ∨ m = k) (hn : n = 1 ∨ n = k) :
    ¬ ForcesIntegral m n := by
  intro h
  obtain ⟨x,hx,hy,p⟩ := noninteger k hk
  have q (i : ℕ) (hi : i = 1 ∨ i = k) : ∃ a : ℤ, x^i-x = (a:ℝ) := by
    rcases hi with rfl|rfl
    · exact ⟨0,by simp⟩
    · exact p
  obtain ⟨z,rfl⟩ := h x (q m hm) (q n hn)
  have : 1 < z := by exact_mod_cast hx
  have : z < 2 := by exact_mod_cast hy
  omega

/-- Exact criterion for MSE 4751885, without a coprimality assumption. -/
theorem criterion {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ForcesIntegral m n ↔ 1 < m ∧ 1 < n ∧ m ≠ n := by
  constructor
  · intro h
    have h1 : m ≠ 1 := fun e => obstruction m n n hn (.inl e) (.inr rfl) h
    have h2 : n ≠ 1 := fun e => obstruction m n m hm (.inr rfl) (.inl e) h
    exact ⟨by omega,by omega,fun e => obstruction m n n hn (.inr e) (.inr rfl) h⟩
  · rintro ⟨u,v,w⟩ x ⟨A,a⟩ ⟨B,b⟩
    have e : x^m-x^1 = (A:ℝ) := by simpa using a
    have f : x^n-x^1 = (B:ℝ) := by simpa using b
    rcases lt_or_gt_of_ne w with h|h
    · simpa using three u h e f
    · simpa using three v h f e

end EqualPowers

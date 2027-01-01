import MixedRatio

namespace Mixed
open Complex
open scoped ComplexConjugate

def Sol (l m n : ℕ) (a b : ℝ) (z : ℂ) : Prop :=
  z ≠ 0 ∧ z^m-(z^l)⁻¹ = (a:ℂ) ∧ z^n-(z^l)⁻¹ = (b:ℂ)

variable {l m n : ℕ} {a b : ℝ} {z w v : ℂ}

theorem norms (h : Sol l m n a b z) :
    Rel l m n a b (normSq z) (2*((z^l)⁻¹).re) := by
  have f (k : ℕ) (c : ℝ) (e : z^k-(z^l)⁻¹ = (c:ℂ)) :
      G l k (normSq z) = c*(c+2*((z^l)⁻¹).re) := by
    rw [G,← map_pow,← map_pow,← map_inv₀,sub_eq_iff_eq_add.mp e,normSq_apply,normSq_apply]
    simp only [add_re,add_im,ofReal_re,ofReal_im]
    ring
  exact ⟨f m a h.2.1,f n b h.2.2⟩

theorem gcd_power (nz : z ≠ 0) (p : z^m = 1) (q : z^n = 1) :
    z^(Nat.gcd m n) = 1 := by
  rw [← zpow_natCast,Nat.gcd_eq_gcd_ab,zpow_add₀ nz,zpow_mul,zpow_mul,
    zpow_natCast,zpow_natCast,p,q,one_zpow,one_zpow,one_mul]

theorem unique (g : Nat.gcd l (Nat.gcd m n) = 1) (h : Sol l m n a b z)
    (k : Sol l m n a b w) (eq : (z^l)⁻¹ = (w^l)⁻¹) : z = w := by
  have ne : z/w ≠ 0 := div_ne_zero h.1 k.1
  have f (j : ℕ) (e : z^j = w^j) : (z/w)^j = 1 := by
    rw [div_pow,e,div_self (pow_ne_zero j k.1)]
  have s := h.2.1.trans k.2.1.symm
  have t := h.2.2.trans k.2.2.symm
  rw [eq] at s t
  have r := gcd_power ne (f l (inv_injective eq))
    (gcd_power ne (f m (sub_left_inj.mp s)) (f n (sub_left_inj.mp t)))
  rw [g,pow_one] at r
  exact (div_eq_one_iff_eq k.1).mp r

theorem conj_sol (h : Sol l m n a b w) : Sol l m n a b (conj w) := by
  refine ⟨by simpa using h.1,?_,?_⟩
  · simpa using congrArg (conj : ℂ → ℂ) h.2.1
  · simpa using congrArg (conj : ℂ → ℂ) h.2.2

theorem same_norm (g : Nat.gcd l (Nat.gcd m n) = 1) (ha : a ≠ 0)
    (h : Sol l m n a b z) (k : Sol l m n a b w) (eq : normSq z = normSq w) :
    z = w ∨ z = conj w := by
  have hz := (norms h).1
  rw [eq] at hz
  have ht := mul_left_cancel₀ ha (hz.symm.trans (norms k).1)
  have hr : ((z^l)⁻¹).re = ((w^l)⁻¹).re := by linarith
  have hn : normSq ((z^l)⁻¹) = normSq ((w^l)⁻¹) := by rw [map_inv₀,map_inv₀,map_pow,map_pow,eq]
  rw [normSq_apply,normSq_apply,hr] at hn
  have hi : ((z^l)⁻¹).im^2 = ((w^l)⁻¹).im^2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with e|e
  · exact .inl (unique g h k (Complex.ext hr e))
  · refine .inr (unique g h (conj_sol k) ?_)
    rw [← map_pow,← map_inv₀]
    exact Complex.ext hr e

theorem not_one (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : Sol l m n a b z) :
    normSq z ≠ 1 := by
  intro eq
  obtain ⟨s,t⟩ := norms h
  simp only [G,eq,one_pow,inv_one,sub_self] at s t
  have p := (mul_eq_zero.mp s.symm).resolve_left ha
  have q := (mul_eq_zero.mp t.symm).resolve_left hb
  exact hab (by linarith)


theorem same_side (g : Nat.gcd l (Nat.gcd m n) = 1) (hm : 0 < m) (hn : m < n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (p : Sol l m n a b v) (hv : 1 < normSq v)
    (h : Sol l m n a b z) (k : Sol l m n a b w) (side : normSq z < 1 ↔ normSq w < 1) :
    z = w ∨ z = conj w := by
  have c := sign hv ha hm hn (norms p)
  have hz := (normSq_pos.mpr h.1)
  have hw := (normSq_pos.mpr k.1)
  have nz := not_one ha hb hab h
  have nw := not_one ha hb hab k
  apply same_norm g ha h k
  exact le_antisymm (order hw hz nw nz side.symm ha hm hn c (norms k) (norms h))
    (order hz hw nz nw side ha hm hn c (norms h) (norms k))

theorem at_most_three {x : ℝ} (g : Nat.gcd l (Nat.gcd m n) = 1)
    (hm : 0 < m) (hn : m < n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : Sol l m n a b (x:ℂ)) (p : Sol l m n a b v) (hv : 1 < normSq v)
    (k : Sol l m n a b w) (hw : normSq w < 1) :
    ∃ q : ℂ, ∀ z : ℂ, Sol l m n a b z → z = x ∨ z = q ∨ z = conj q := by
  by_cases s : normSq (x:ℂ) < 1
  · refine ⟨v,fun z hz => ?_⟩
    by_cases u : normSq z < 1
    · have f := same_side g hm hn ha hb hab p hv hz h (iff_of_true u s)
      exact .inl (by simpa using f)
    · exact .inr (same_side g hm hn ha hb hab p hv hz p (iff_of_false u hv.not_gt))
  · refine ⟨w,fun z hz => ?_⟩
    by_cases u : normSq z < 1
    · exact .inr (same_side g hm hn ha hb hab p hv hz k (iff_of_true u hw))
    · have f := same_side g hm hn ha hb hab p hv hz h (iff_of_false u s)
      exact .inl (by simpa using f)

end Mixed

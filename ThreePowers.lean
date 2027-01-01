import PowerModuli

/-! Three distinct natural powers of a real number cannot have the same
nonzero fractional part. The exponent zero is allowed. -/
namespace EqualPowers
open Complex Polynomial
variable {l m n : ℕ} {x : ℝ} {A B : ℤ}

theorem rigid (hl : 0 < l) (hm : l < m) (hn : m < n)
    (ha : A ≠ 0) (hb : B ≠ 0) (hab : A ≠ B)
    (a : x^m-x^l = (A:ℝ)) (b : x^n-x^l = (B:ℝ))
    {z : ℂ} (c : z^m-z^l = (A:ℂ)) (d : z^n-z^l = (B:ℂ)) :
    z^l = (x:ℂ)^l := by
  have e := norm_eq (z := (x:ℂ)) (m := m) (l := l) (a := A) (by exact_mod_cast a)
  have f := norm_eq (z := (x:ℂ)) (m := n) (l := l) (a := B) (by exact_mod_cast b)
  have g := norm_eq (z := z) (m := m) (l := l) (a := A) (by exact_mod_cast c)
  have j := norm_eq (z := z) (m := n) (l := l) (a := B) (by exact_mod_cast d)
  have p := outside ha hb hab hl hm hn (normSq_nonneg _) e f
  have q := outside ha hb hab hl hm hn (normSq_nonneg _) g j
  have aa : (A:ℝ) ≠ 0 := by exact_mod_cast ha
  have eq := le_antisymm (ordered aa hm hn p q e f g j) (ordered aa hm hn q p g j e f)
  rw [eq] at g
  have same := mul_left_cancel₀ aa (g.symm.trans e)
  have h : normSq (z^l) = normSq ((x:ℂ)^l) := by rw [map_pow,map_pow,eq]
  rw [← ofReal_pow,normSq_ofReal,normSq_apply] at h
  rw [← ofReal_pow] at same ⊢
  simp only [ofReal_re] at same
  have r : (z^l).re = x^l := by linarith
  rw [r] at h
  exact Complex.ext r (show (z^l).im = 0 by nlinarith)

theorem integral (hm : l < m) (a : x^m-x^l = (A:ℝ)) : IsIntegral ℤ (x:ℂ) := by
  refine ⟨X^m-(X^l+C A),monic_X_pow_sub ?_,?_⟩
  · apply lt_of_le_of_lt (degree_add_le _ _)
    rw [degree_X_pow]
    exact max_lt (by exact_mod_cast hm)
      (lt_of_le_of_lt degree_C_le (by exact_mod_cast (show 0 < m by omega)))
  · change aeval (x : ℂ) (X^m-(X^l+C A) : ℤ[X]) = 0
    simp only [map_sub,map_add,map_pow,aeval_X,aeval_C,algebraMap_int_eq,Int.coe_castRingHom]
    exact_mod_cast (show x^m-(x^l+(A:ℝ)) = 0 by linarith)

theorem fixed (hl : 0 < l) (hm : l < m) (hn : m < n)
    (ha : A ≠ 0) (hb : B ≠ 0) (hab : A ≠ B)
    (a : x^m-x^l = (A:ℝ)) (b : x^n-x^l = (B:ℝ)) : ∃ w : ℤ, x^l = (w:ℝ) := by
  have hi := integral hm a
  let L := algebraicClosure ℚ ℂ
  let v : L := ⟨x,mem_algebraicClosure_iff'.mpr hi.tower_top⟩
  have e (k : ℕ) (z : ℤ) (h : x^k-x^l = (z:ℝ)) : v^k-v^l = (z:L) := by
    apply L.val.injective
    rw [map_sub,map_pow,map_pow,map_intCast]
    change (x:ℂ)^k-(x:ℂ)^l = z
    exact_mod_cast h
  have : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have hr : v^l ∈ Set.range (algebraMap ℚ L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    apply L.val.injective
    rw [map_pow,map_pow,map_pow]
    apply rigid hl hm hn ha hb hab a b
    · simp only [← map_pow,← map_sub,e m A a,map_intCast]
    · simp only [← map_pow,← map_sub,e n B b,map_intCast]
  obtain ⟨r,er⟩ := hr
  have cr : (r:ℂ) = (x:ℂ)^l := by
    have eq := congrArg L.val er
    rw [map_pow,L.val.commutes] at eq
    exact eq
  have ir : IsIntegral ℤ r := isIntegral_ratCast_iff.mp (cr.symm ▸ hi.pow l : IsIntegral ℤ (r:ℂ))
  have : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp ir
  have ew : (w:ℚ) = r := hw
  rw [← ew] at cr
  exact ⟨w,by exact_mod_cast cr.symm⟩

theorem three (hm : l < m) (hn : m < n) (a : x^m-x^l = (A:ℝ)) (b : x^n-x^l = (B:ℝ)) :
    ∃ w : ℤ, x^l = (w:ℝ) := by
  by_cases hl : l = 0
  · exact ⟨1,by simp [hl]⟩
  by_cases h : x = 0
  · exact ⟨0,by simp [h,hl]⟩
  by_cases he : |x| = 1
  · rcases eq_or_eq_neg_of_abs_eq (by simpa using he : |x| = |(1:ℝ)|) with rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨(-1:ℤ)^l,by push_cast; rfl⟩
  have ne (i j : ℕ) (hij : i < j) : x^j ≠ x^i := by
    intro eq
    have z := congrArg abs eq
    rw [abs_pow,abs_pow] at z
    exact hij.ne ((pow_right_inj₀ (abs_pos.mpr h) he).mp z).symm
  apply fixed (by omega) hm hn _ _ _ a b
  · rintro rfl
    exact ne _ _ hm (sub_eq_zero.mp (by simpa using a))
  · rintro rfl
    exact ne _ _ (hm.trans hn) (sub_eq_zero.mp (by simpa using b))
  · rintro rfl
    exact ne _ _ hn (by linarith)

/-- The strongest ordered form of MSE 382227. -/
theorem fractional_parts (hm : l < m) (hn : m < n)
    (a : Int.fract (x^m) = Int.fract (x^l)) (b : Int.fract (x^n) = Int.fract (x^l)) :
    Int.fract (x^l) = 0 := by
  obtain ⟨_,h⟩ := Int.fract_eq_fract.mp a
  obtain ⟨_,k⟩ := Int.fract_eq_fract.mp b
  obtain ⟨z,e⟩ := three hm hn h k
  rw [e,Int.fract_intCast]

theorem no_three (lm : l ≠ m) (mn : m ≠ n) (ln : l ≠ n)
    (a : Int.fract (x^l) = Int.fract (x^m)) (b : Int.fract (x^m) = Int.fract (x^n)) :
    Int.fract (x^l) = 0 := by
  rcases lt_or_gt_of_ne lm with h|h
  · rcases lt_or_gt_of_ne mn with k|k
    · exact fractional_parts h k a.symm (a.trans b).symm
    rcases lt_or_gt_of_ne ln with r|r
    · exact fractional_parts r k (a.trans b).symm a.symm
    · exact (a.trans b).trans (fractional_parts r h (a.trans b) b)
  · rcases lt_or_gt_of_ne ln with k|k
    · exact a.trans (fractional_parts h k a b.symm)
    rcases lt_or_gt_of_ne mn with r|r
    · exact a.trans (fractional_parts r k b.symm a)
    · exact (a.trans b).trans (fractional_parts r h b (a.trans b))

end EqualPowers

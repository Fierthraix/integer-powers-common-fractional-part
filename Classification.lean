import PairsExist
namespace Mixed
open Set

theorem triple {l m n : ℕ} {y : ℝ} (p : 1 < y) (hl : 0 < l)
    (e : y^n-y^m=1) (a : ℤ) (u : (y^m-a)*y^l=1) {d : ℤ} (h : d ≠ 0) :
    Works {-(l:ℤ)*d,(m:ℤ)*d,(n:ℤ)*d} := by
  let x := y^((d:ℝ)⁻¹)
  have py := zero_lt_one.trans p
  have f : x^d=y := by
    unfold x
    rw [← Real.rpow_mul_intCast py.le,inv_mul_cancel₀ (by exact_mod_cast h : (d:ℝ)≠0),
      Real.rpow_one]
  have g : Int.fract (y^m) = (y^l)⁻¹ := by
    refine Int.fract_eq_iff.mpr ⟨by positivity,inv_lt_one_of_one_lt₀ (one_lt_pow₀ p hl.ne'),a,?_⟩
    have w : y^m-a=(y^l)⁻¹ := by field_simp; linarith
    linarith
  have v : Int.fract (y^n) = Int.fract (y^m) := Int.fract_eq_fract.mpr ⟨1,by simpa using e⟩
  refine ⟨x,(Real.rpow_pos_of_pos py _).ne',_,by exact (inv_pos.mpr (pow_pos py l)).ne',?_⟩
  intro i hi
  simp only [mem_insert_iff,mem_singleton_iff] at hi
  rcases hi with rfl|rfl|rfl
  · rw [mul_comm,zpow_mul,f,zpow_neg,zpow_natCast,small_inv p hl]
  · rw [mul_comm,zpow_mul,f,zpow_natCast,g]
  rw [mul_comm,zpow_mul,f,zpow_natCast,v,g]

theorem sufficiency {S : Set ℤ} (z : 0 ∉ S) (h : Pattern S) : Works S := by
  rcases h with w|⟨d,p,e⟩
  · exact small_sets z w
  rcases e with rfl|rfl|rfl|rfl
  · obtain ⟨y,t,g⟩ := realize (by decide : 1<2)
    have u := triple t (by decide : 0<1) g 1 (by norm_num at g ⊢; linarith) p
    simpa using u
  · obtain ⟨y,t,g⟩ := realize (by decide : 1<3)
    have u := triple t (by decide : 0<4) g 1 (by
      norm_num at g ⊢; exact root_four (by linarith)) p
    simpa using u
  · obtain ⟨y,t,g⟩ := realize (by decide : 1<3)
    rw [pow_one] at g
    have c : y^3=y+1 := by linarith
    have u := triple t (by decide : 0<9) (m:=4) (n:=5)
      (by linarith [root_four c]) 3 (by norm_num; exact root_nine c) p
    simpa using u
  obtain ⟨y,t,g⟩ := realize (by decide : 2<3)
  have u := triple t (by decide : 0<5) g 2 (by norm_num; exact root_five (by linarith)) p
  simpa using u

theorem classification : Classification :=
  fun _ z => ⟨fun h => necessity h z,sufficiency z⟩

end Mixed

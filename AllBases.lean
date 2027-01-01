import BaseRoots
namespace Mixed
variable {S : Set ℤ} {x : ℝ}

theorem catalogue_of_common (z : 0 ∉ S) (s : 2 < S.encard) (h : Common x S) :
    Catalogue x S := by
  obtain ⟨d,p,e⟩ := (necessity (show Works S from ⟨x,h⟩) z).resolve_left s.not_ge
  refine ⟨d,p,?_⟩
  rcases e with rfl|rfl|rfl|rfl
  · have q := fixed_base (d:=d) (x:=x) (l:=1) (m:=1) (n:=2)
      (by decide) (by decide) (by decide) (by decide) (by simpa using h)
    norm_num at q
    exact .inl ⟨rfl,q⟩
  · have q := fixed_base (d:=d) (x:=x) (l:=4) (m:=1) (n:=3)
      (by decide) (by decide) (by decide) (by decide) (by simpa using h)
    norm_num at q
    exact .inr (.inl ⟨.inl rfl,q⟩)
  · have q := fixed_base (d:=d) (x:=x) (l:=9) (m:=4) (n:=5)
      (by decide) (by decide) (by decide) (by decide) (by simpa using h)
    norm_num at q
    exact .inr (.inl ⟨.inr rfl,q⟩)
  · have q := fixed_base (d:=d) (x:=x) (l:=5) (m:=2) (n:=3)
      (by decide) (by decide) (by decide) (by decide) (by simpa using h)
    norm_num at q
    exact .inr (.inr ⟨rfl,q⟩)

theorem quadratic_common {d : ℤ} (p : x ≠ 0)
    (f : (x^d)^2=x^d+1) : Common x {-d,d,2*d} := by
  let y := x^d
  have u : y ≠ 0 := zpow_ne_zero _ p
  have g : y^2=y+1 := f
  have e : y-y⁻¹=1 := by field_simp; linarith
  have v : Int.fract y ≠ 0 := by
    intro r
    obtain ⟨a,w⟩ := Int.fract_eq_zero_iff.mp r
    have b : a^2=a+1 := by exact_mod_cast (show (a:ℝ)^2=a+1 by rw [w]; exact g)
    have h : a ≤ -1 ∨ a = 0 ∨ a = 1 ∨ 2 ≤ a := by omega
    rcases h with h|h|h|h <;> nlinarith
  have a : Int.fract (y⁻¹) = Int.fract y := (Int.fract_eq_fract.mpr ⟨1,by simpa using e⟩).symm
  have b : Int.fract (y^2) = Int.fract y := Int.fract_eq_fract.mpr ⟨1,by norm_num; linarith⟩
  refine ⟨p,_,v,?_⟩
  intro i hi
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rcases hi with rfl|rfl|rfl
  · rw [zpow_neg]; exact a
  · rfl
  rw [mul_comm,zpow_mul,show (2:ℤ)=((2:ℕ):ℤ) from rfl,zpow_natCast]
  exact b

theorem cubic_common {d : ℤ} {l m n : ℕ} (px : x ≠ 0)
    (p : 1 < x^d) (hl : 0 < l)
    (e : (x^d)^n-(x^d)^m=1) (a : ℤ) (u : ((x^d)^m-a)*(x^d)^l=1) :
    Common x {-(l:ℤ)*d,(m:ℤ)*d,(n:ℤ)*d} := by
  let y := x^d
  have py : 0 < y := zero_lt_one.trans p
  have g : Int.fract (y^m) = (y^l)⁻¹ := by
    refine Int.fract_eq_iff.mpr ⟨by positivity,inv_lt_one_of_one_lt₀ (one_lt_pow₀ p hl.ne'),a,?_⟩
    change (y^m-a)*y^l=1 at u
    have w : y^m-a=(y^l)⁻¹ := by field_simp; linarith
    linarith
  have v : Int.fract (y^n) = Int.fract (y^m) := Int.fract_eq_fract.mpr ⟨1,by simpa using e⟩
  refine ⟨px,_,(inv_pos.mpr (pow_pos py l)).ne',?_⟩
  intro i hi
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rcases hi with rfl|rfl|rfl
  · rw [mul_comm,zpow_mul,zpow_neg,zpow_natCast,small_inv p hl]
  · rw [mul_comm,zpow_mul,zpow_natCast]; exact g
  rw [mul_comm,zpow_mul,zpow_natCast]
  exact v.trans g

theorem common_of_catalogue (p : x ≠ 0) (h : Catalogue x S) : Common x S := by
  obtain ⟨d,_,e⟩ := h
  rcases e with ⟨rfl,e⟩|⟨rfl|rfl,q,f⟩|⟨rfl,q,f⟩
  · exact quadratic_common p e
  · have u := cubic_common p q (by decide : 0<4) (m:=1) (n:=3)
      (by rw [pow_one]; linarith) 1 (by simpa using root_four f)
    simpa using u
  · have u := cubic_common p q (by decide : 0<9) (m:=4) (n:=5)
      (by linarith [root_four f]) 3 (by norm_num; exact root_nine f)
    simpa using u
  have u := cubic_common p q (by decide : 0<5) (m:=2) (n:=3)
    (by linarith) 2 (by norm_num; exact root_five f)
  simpa using u

theorem all_bases (p : x ≠ 0) (z : 0 ∉ S) (s : 2 < S.encard) :
    Common x S ↔ Catalogue x S :=
  ⟨catalogue_of_common z s,common_of_catalogue p⟩

end Mixed

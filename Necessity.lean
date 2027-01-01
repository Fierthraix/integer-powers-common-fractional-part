import PrimitiveList
namespace Mixed
open Set
variable {S : Set ℤ}

def reflected (S : Set ℤ) := (fun i => -i) ⁻¹' S

theorem reflected_card (S : Set ℤ) : (reflected S).encard = S.encard :=
  encard_preimage_of_injective_subset_range (fun _ _ e => neg_injective e)
    (fun i _ => ⟨-i,neg_neg i⟩)

theorem invert (h : Works S) : Works (reflected S) := by
  obtain ⟨x,p,r,q,h⟩ := h
  refine ⟨x⁻¹,inv_ne_zero p,r,q,?_⟩
  intro i hi
  simpa only [zpow_neg,inv_zpow] using h (-i) hi

theorem reflect_pattern (h : Pattern (reflected S)) : Pattern S := by
  rcases h with h|⟨d,hd,e⟩
  · exact .inl (by rwa [reflected_card] at h)
  refine .inr ⟨-d,neg_ne_zero.mpr hd,?_⟩
  have a : S = reflected (reflected S) := by ext i; simp [reflected]
  rw [a]
  rcases e with e|e|e|e
  · left; rw [e]; ext i; simp only [reflected,mem_preimage,mem_insert_iff,mem_singleton_iff]; omega
  · right; left; rw [e]; ext i; simp only [reflected,mem_preimage,mem_insert_iff,mem_singleton_iff]; omega
  · right; right; left; rw [e]; ext i; simp only [reflected,mem_preimage,mem_insert_iff,mem_singleton_iff]; omega
  right; right; right; rw [e]; ext i; simp only [reflected,mem_preimage,mem_insert_iff,mem_singleton_iff]; omega

theorem oriented (h : Works S) (z : 0 ∉ S) (c : 2 < S.encard) {a b : ℤ}
    (pa : 0 < a) (l : a < b) (ma : a ∈ S) (mb : b ∈ S) : Pattern S := by
  obtain ⟨x,p,r,q,h⟩ := h
  have pow_eq (i : ℤ) (hi : i ∈ S) (g : 0 < i) : Int.fract (x^i.toNat) = r := by
    rw [← zpow_natCast,Int.toNat_of_nonneg g.le,h i hi]
  have ep := pow_eq a ma pa
  have eq := pow_eq b mb (by omega)
  have pos (i) (hi : i ∈ S) (g : 0 < i) : i=a ∨ i=b := by
    by_contra! v
    exact q (ep.symm.trans (EqualPowers.no_three (by omega) (by omega) (by omega)
      (ep.trans eq.symm) (eq.trans (pow_eq i hi g).symm)))
  have neg (i) (hi : i ∈ S) (g : i < 0) : scaled (-i).toNat a.toNat b.toNat := by
    have u : Int.fract ((x^(-i).toNat)⁻¹) = r := by
      rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),← zpow_neg,neg_neg,h i hi]
    exact scaled_list (by omega) (by omega) (by omega) p
      (ep.trans u.symm) (eq.trans u.symm) (ep ▸ q)
  obtain ⟨i,mi,ni⟩ : ∃ i ∈ S, i < 0 := by
    by_contra! v
    have sub : S ⊆ {a,b} := by
      intro i hi
      have := v i hi
      have : i ≠ 0 := by rintro rfl; contradiction
      exact (mem_insert_iff.mpr ((pos i hi (by omega)).imp_right mem_singleton_iff.mpr))
    exact c.not_ge ((encard_le_encard sub).trans_eq (encard_pair l.ne))
  have s : S = {i,a,b} := by
    ext j
    simp only [mem_insert_iff,mem_singleton_iff]
    constructor
    · intro hj
      rcases lt_trichotomy j 0 with n|n|n
      · left
        obtain ⟨d,pd,w⟩ := neg i mi ni
        obtain ⟨e,pe,t⟩ := neg j hj n
        omega
      · exact (z (n ▸ hj)).elim
      exact .inr (pos j hj n)
    rintro (rfl|rfl|rfl) <;> assumption
  obtain ⟨d,pd,e⟩ := neg i mi ni
  refine .inr ⟨d,by omega,?_⟩
  rw [s]
  rcases e with e|e|e|e
  · left; ext j; simp only [mem_insert_iff,mem_singleton_iff]; omega
  · right; left; ext j; simp only [mem_insert_iff,mem_singleton_iff]; omega
  · right; right; left; ext j; simp only [mem_insert_iff,mem_singleton_iff]; omega
  right; right; right; ext j; simp only [mem_insert_iff,mem_singleton_iff]; omega

theorem necessity (h : Works S) (z : 0 ∉ S) : Pattern S := by
  by_cases c : S.encard ≤ 2
  · exact .inl c
  have t := lt_of_not_ge c
  let f := fun i : ℤ => if 0 < i then 1 else (0:ℕ)
  have a : MapsTo f S ({0,1} : Set ℕ) := by
    intro i _
    simp [f]
    omega
  have u : ({0,1} : Set ℕ).encard < S.encard := by rwa [encard_pair (by decide : (0:ℕ) ≠ 1)]
  obtain ⟨i,hi,j,hj,n,e⟩ := exists_ne_map_eq_of_encard_lt_of_maps_to u a
  have iz : i ≠ 0 := by rintro rfl; contradiction
  have jz : j ≠ 0 := by rintro rfl; contradiction
  have g (v w : ℤ) (hv : v ∈ S) (hw : w ∈ S) (l : v < w) (k : w < 0) : Pattern S :=
    reflect_pattern (oriented (invert h) (by simpa [reflected] using z)
      (by rwa [reflected_card]) (show 0 < -w by omega) (show -w < -v by omega)
      (by simpa [reflected] using hw) (by simpa [reflected] using hv))
  unfold f at e
  rcases lt_or_gt_of_ne n with l|l
  · by_cases p : 0 < i
    · exact oriented h z t p l hi hj
    exact g _ _ hi hj l (by split_ifs at e; omega)
  by_cases p : 0 < j
  · exact oriented h z t p l hj hi
  exact g _ _ hj hi l (by split_ifs at e; omega)

end Mixed

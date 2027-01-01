import MixedReduction

namespace Mixed
open Polynomial Complex
open scoped ComplexConjugate

variable {l m n : ℕ} {x : ℝ} {A B : ℤ}

/-- Degree reduction in the mixed-sign problem. -/
theorem cubic_order (hl : 0 < l) (hm : 0 < m) (hn : m < n)
    (g : Nat.gcd l (Nat.gcd m n) = 1)
    (ha : A ≠ 0) (hb : B ≠ 0) (hab : A ≠ B)
    (f : Sol l m n A B (x:ℂ))
    (deg : (minpoly ℤ (x:ℂ)).natDegree = 3) (j : ℤ) :
    0 ≤ ((j:ℝ)-x)*((eval j (minpoly ℤ (x:ℂ)) : ℤ):ℝ) := by
  classical
  have aa : (A:ℝ) ≠ 0 := by exact_mod_cast ha
  have bb : (B:ℝ) ≠ 0 := by exact_mod_cast hb
  have ab : (A:ℝ) ≠ B := by exact_mod_cast hab
  have e := (root_tri hl (z := (x:ℂ)) (A := A) (m := m)).mpr ⟨f.1,f.2.1⟩
  have d := (root_tri hl (z := (x:ℂ)) (A := B) (m := n)).mpr ⟨f.1,f.2.2⟩
  have hi : IsIntegral ℤ (x:ℂ) := ⟨_,monic_tri hm,e⟩
  have : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  let S := (minpoly ℤ (x:ℂ)).aroots ℂ
  have mem : (x:ℂ) ∈ S := mem_aroots.mpr ⟨minpoly.ne_zero hi,minpoly.aeval _ _⟩
  have sol (z : ℂ) (h : z ∈ S) : Sol l m n A B z := by
    have ez := (mem_aroots.mp h).2
    have a := (root_tri hl).mp (aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.isIntegrallyClosed_dvd hi e) ez)
    have b := (root_tri hl).mp (aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.isIntegrallyClosed_dvd hi d) ez)
    exact ⟨a.1,a.2,b.2⟩
  obtain ⟨⟨w,hw,hw'⟩,⟨v,hv,hv'⟩⟩ := both (S := S) (by intro h; rw [h] at mem; exact Multiset.notMem_zero _ mem)
    (prod_one hl hm e) (fun z h => not_one aa bb ab (sol z h))
  obtain ⟨t,ht⟩ := at_most_three g hm hn aa bb ab f (sol v hv) hv' (sol w hw) hw'
  let T : Finset ℂ := {(x:ℂ),t,conj t}
  have sub : S.toFinset ⊆ T := by
    intro z hz
    simpa only [T,Finset.mem_insert,Finset.mem_singleton] using
      ht z (sol z (Multiset.mem_toFinset.mp hz))
  have c : S.toFinset.card = 3 := by
    unfold S
    rw [Multiset.toFinset_card_of_nodup (roots_distinct hi),aroots_def,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,(minpoly.monic hi).natDegree_map,deg]
  have eq := Finset.eq_of_subset_of_card_le sub
    (Finset.card_le_three.trans c.ge)
  have r : S = {(x:ℂ),t,conj t} := by
    have h : T.card = 3 := eq ▸ c
    have b : (x:ℂ) ∉ ({t,conj t} : Finset ℂ) := by
      intro u
      unfold T at h
      rw [Finset.card_insert_of_mem u] at h
      exact (by decide : ¬3 ≤ 2) (h ▸ (Finset.card_le_two (a:=t) (b:=conj t)))
    unfold T at h
    rw [Finset.card_insert_of_notMem b] at h
    have a : t ∉ ({conj t} : Finset ℂ) := by
      rw [Finset.mem_singleton]
      exact Finset.card_pair_eq_two_iff.mp (by omega)
    have v := congrArg Finset.val eq
    rw [Multiset.toFinset_val,show S.dedup = S from (roots_distinct hi).dedup] at v
    rw [v]
    unfold T
    rw [Finset.insert_val_of_notMem b,Finset.insert_val_of_notMem a]
    rfl
  let P := minpoly ℤ (x:ℂ)
  have u := (IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))).eval_eq_prod_roots_of_monic
    ((minpoly.monic hi).map _) (j:ℂ)
  change (P.map (algebraMap ℤ ℂ)).roots = _ at r
  rw [r,← show (algebraMap ℤ ℂ) j = (j:ℂ) by simp,eval_map_apply] at u
  have e : ((eval j P : ℤ):ℝ) = ((j:ℝ)-x)*normSq ((j:ℂ)-t) := by
    apply ofReal_injective
    rw [ofReal_mul,← mul_conj]
    simpa [mul_assoc] using u
  change 0 ≤ ((j:ℝ)-x)*((eval j P : ℤ):ℝ)
  rw [e,← mul_assoc,← sq]
  exact mul_nonneg (sq_nonneg _) (normSq_nonneg _)

end Mixed

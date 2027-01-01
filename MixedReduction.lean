import MixedDegree

namespace Mixed
open Polynomial Complex
open scoped ComplexConjugate

variable {l m n : ℕ} {x : ℝ} {A B : ℤ}

/-- Degree reduction in the mixed-sign problem. -/
theorem degree_gap (hl : 0 < l) (hm : 0 < m) (hn : m < n)
    (g : Nat.gcd l (Nat.gcd m n) = 1)
    (ha : A ≠ 0) (hb : B ≠ 0) (hab : A ≠ B)
    (f : Sol l m n A B (x:ℂ)) :
    (minpoly ℤ (x:ℂ)).natDegree ≤ 3 ∧ |B-A| = 1 := by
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
  constructor
  · have sub : S.toFinset ⊆ {(x:ℂ),t,conj t} := by
      intro z hz
      simpa only [Finset.mem_insert,Finset.mem_singleton] using
        ht z (sol z (Multiset.mem_toFinset.mp hz))
    have h := (Finset.card_le_card sub).trans Finset.card_le_three
    unfold S at h
    rw [Multiset.toFinset_card_of_nodup (roots_distinct hi),aroots_def,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,(minpoly.monic hi).natDegree_map] at h
    exact h
  · have p := sol w hw
    have eq : w^n-w^m = ((B-A:ℤ):ℂ) := by
      push_cast
      have p1 := p.2.1
      have p2 := p.2.2
      push_cast at p1 p2
      linear_combination p2-p1
    rw [normSq_eq_norm_sq] at hw'
    have lt : ‖w‖ < 1 := by nlinarith
    have h : ‖w^n-w^m‖ < 2 := by
      apply lt_of_le_of_lt (norm_sub_le _ _)
      rw [norm_pow,norm_pow]
      linarith [pow_lt_one₀ (norm_nonneg w) lt hm.ne',
        pow_lt_one₀ (norm_nonneg w) lt (hm.trans hn).ne']
    rw [eq,Complex.norm_intCast] at h
    have b : |B-A| < 2 := by exact_mod_cast h
    have pos := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
    omega

/-- The original integer-exponent question, and the proposed classification.
Only the named reductions in this namespace are asserted in Lean. -/
def Works (S : Set ℤ) := ∃ x : ℝ, x ≠ 0 ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ n ∈ S, Int.fract (x^n) = r
def Pattern (S : Set ℤ) := S.encard ≤ 2 ∨ ∃ d : ℤ, d ≠ 0 ∧
  (S = {-d,d,2*d} ∨ S = {-4*d,d,3*d} ∨ S = {-9*d,4*d,5*d} ∨ S = {-5*d,2*d,3*d})
def Classification : Prop := ∀ S : Set ℤ, 0 ∉ S → (Works S ↔ Pattern S)

theorem reduction (hl : 0 < l) (hm : 0 < m) (hn : m < n)
    (g : Nat.gcd l (Nat.gcd m n) = 1) (hx : x ≠ 0)
    (e : Int.fract (x^m) = Int.fract ((x^l)⁻¹))
    (d : Int.fract (x^n) = Int.fract ((x^l)⁻¹))
    (nz : Int.fract (x^m) ≠ 0) :
    (minpoly ℤ (x:ℂ)).natDegree ≤ 3 ∧ |x^n-x^m| = 1 := by
  obtain ⟨a,ea⟩ := Int.fract_eq_fract.mp e
  obtain ⟨b,eb⟩ := Int.fract_eq_fract.mp d
  have ne : |x| ≠ 1 := by
    intro he
    apply nz
    rcases eq_or_eq_neg_of_abs_eq (by simpa using he : |x| = |(1:ℝ)|) with rfl|rfl
    · simp
    · have t := Int.fract_intCast (R := ℝ) ((-1:ℤ)^m)
      push_cast at t
      exact t
  have dif (i j : ℕ) (h : i < j) : x^j ≠ x^i := by
    intro eq
    have z := congrArg abs eq
    rw [abs_pow,abs_pow] at z
    exact h.ne ((pow_right_inj₀ (abs_pos.mpr hx) ne).mp z).symm
  have nzero (j : ℕ) (k : ℤ) (q : x^j-(x^l)⁻¹ = (k:ℝ)) : k ≠ 0 := by
    rintro rfl
    have f := sub_eq_zero.mp (show x^j-(x^l)⁻¹ = 0 by simpa using q)
    apply dif 0 (j+l) (by omega)
    rw [pow_zero,pow_add,f,inv_mul_cancel₀ (pow_ne_zero l hx)]
  have ab : a ≠ b := by
    rintro rfl
    exact dif m n hn (by linarith)
  have f : Sol l m n a b (x:ℂ) :=
    ⟨by exact_mod_cast hx,by exact_mod_cast ea,by exact_mod_cast eb⟩
  obtain ⟨h,k⟩ := degree_gap hl hm hn g (nzero m a ea) (nzero n b eb) ab f
  refine ⟨h,?_⟩
  rw [show x^n-x^m = ((b-a:ℤ):ℝ) by push_cast; linarith]
  exact_mod_cast k

end Mixed

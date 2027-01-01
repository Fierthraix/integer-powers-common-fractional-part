import CubicSign
namespace Mixed
open Polynomial Complex

def Signed (x : ℝ) := ∃ P : ℤ[X], P = minpoly ℤ (x:ℂ) ∧ P.Monic ∧ 0 < P.natDegree ∧ P.natDegree ≤ 3 ∧
  aeval (x:ℂ) P = 0 ∧ (eval 0 P = 1 ∨ eval 0 P = -1) ∧
  (eval 1 P = 1 ∨ eval 1 P = -1) ∧
  (eval (-1) P = 1 ∨ eval (-1) P = -1 ∨ eval (-1) P = 3 ∨ eval (-1) P = -3) ∧
  (P.natDegree = 3 → ∀ j : ℤ, 0 ≤ ((j:ℝ)-x)*((eval j P:ℤ):ℝ))

variable {l m n : ℕ} {x : ℝ}

theorem pm_pow (n : ℕ) : (-1:ℤ)^n = 1 ∨ (-1:ℤ)^n = -1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem signature (hl : 0 < l) (hm : 0 < m) (hn : m < n)
    (g : Nat.gcd l (Nat.gcd m n) = 1) (hx : x ≠ 0)
    (e : Int.fract (x^m) = Int.fract ((x^l)⁻¹))
    (d : Int.fract (x^n) = Int.fract ((x^l)⁻¹))
    (nz : Int.fract (x^m) ≠ 0) :
    Signed x ∧ |x^n-x^m| = 1 := by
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
  have u : b-a = 1 ∨ b-a = -1 := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp k
  have eq : x^n-x^m = ((b-a:ℤ):ℝ) := by push_cast; linarith
  have root := (root_tri hl (z := (x:ℂ)) (A := a) (m := m)).mpr ⟨f.1,f.2.1⟩
  have hi : IsIntegral ℤ (x:ℂ) := ⟨_,monic_tri hm,root⟩
  have : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  let P := minpoly ℤ (x:ℂ)
  have dv : P ∣ X^n-X^m-C (b-a) := minpoly.isIntegrallyClosed_dvd hi (by
    simp only [map_sub,map_pow,aeval_X,aeval_C,algebraMap_int_eq,Int.coe_castRingHom]
    exact sub_eq_zero.mpr (by exact_mod_cast eq))
  have v (j : ℤ) : eval j P ∣ j^n-j^m-(b-a) := by
    have t := (evalRingHom j).map_dvd dv
    simpa using t
  have r (j : ℤ) (t : IsUnit (j^n-j^m-(b-a))) := Int.isUnit_iff.mp (isUnit_of_dvd_unit (v j) t)
  refine ⟨⟨P,rfl,minpoly.monic hi,minpoly.natDegree_pos hi,h,minpoly.aeval _ _,r 0 ?_,r 1 ?_,?_,
    cubic_order hl hm hn g (nzero m a ea) (nzero n b eb) ab f⟩,?_⟩
  · rw [Int.isUnit_iff,zero_pow (hm.trans hn).ne',zero_pow hm.ne']; omega
  · rw [Int.isUnit_iff,one_pow,one_pow]; omega
  · have w : (eval (-1) P).natAbs ∣ 3 := by
      have l := Int.natAbs_dvd_natAbs.mpr (v (-1))
      have a1 := pm_pow n
      have c := pm_pow m
      have t : ((-1:ℤ)^n-(-1)^m-(b-a)).natAbs = 1 ∨ ((-1:ℤ)^n-(-1)^m-(b-a)).natAbs = 3 := by omega
      exact l.trans (by rcases t with e|e <;> rw [e]; decide)
    have := (Nat.dvd_prime Nat.prime_three).mp w
    omega
  rw [eq]; exact_mod_cast k

end Mixed

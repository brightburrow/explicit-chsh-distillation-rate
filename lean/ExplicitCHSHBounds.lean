/-!
  ExplicitCHSHBounds.lean
  Standalone Lean 4 (v4.33.1) formal verification — zero Mathlib, zero external
  dependencies, zero unfinished proofs, zero custom axioms, zero option overrides.

  Formally verifies the 12 core algebraic, order, binomial, and inductive
  inequalities underlying Theorems 1, 2, and 3:
    1.  `degree3_receiver_bound`          : 4(s - 1)^2 ≤ s^2 (s^2 - 1)^2 for s ≥ 1
    2.  `overflow_flag_bound`             : (r - 1)^2 ≤ r (r - 1)^2 for r ≥ 1
    3.  `mollifier_quadratic_shift`       : 2(y + t)^2 - (3/2)y^2 + 3/8 ≥ 0 for |t| ≤ 1/4
    4.  `hilbert_duality_overlap_bound`   : (e - o)/(e + o) ≥ 4/5 for e ≥ 9/16, 0 ≤ o ≤ 1/16
    5.  `theorem1_tau_gt_half`            : |1 - τ| ≤ y < τ → τ > 1/2
    6.  `theorem1_V_upper` & `theorem1_core_chain` : full Theorem 1 parameter chain
    7.  `half_disk_poisson_positivity` & `half_disk_poisson_lower_bound` : P_diam ≥ 11/(24 t^2)
    8.  `central_binomial_lower` & `central_binomial_upper` : (4k+1)C(2k,k)^2 ≥ 16^k ≥ (2k+1)C(2k,k)^2
    9.  `complex_telescoping_bound`       : |a^M - b^M|^2 ≤ M^2 |a - b|^2 for |a|, |b| ≤ 1
    10. `single_pair_norm_remainder`      : 0 ≤ 1/s - (1 - (x+y)/2) ≤ (3/8)(x+y)^2
    11. `single_pair_cubic_envelope` & `single_pair_quartic_envelope`
    12. `chsh_parameter_pinning`          : uniform dimension-free CHSH parameter bounds
-/

namespace ExplicitCHSH

/-! ## Exact rational numbers Q (pure Lean 4 core, no Mathlib) -/

structure Q where
  n : Int
  d : Nat
  hd : 0 < d

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by omega⟩
def ofFrac (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def neg (a : Q) : Q := ⟨-a.n, a.d, a.hd⟩
def add (a b : Q) : Q := ⟨a.n * (b.d : Int) + b.n * (a.d : Int), a.d * b.d, Nat.mul_pos a.hd b.hd⟩
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q := ⟨a.n * b.n, a.d * b.d, Nat.mul_pos a.hd b.hd⟩
def sq (a : Q) : Q := mul a a

def le (a b : Q) : Prop := a.n * (b.d : Int) ≤ b.n * (a.d : Int)
def lt (a b : Q) : Prop := a.n * (b.d : Int) < b.n * (a.d : Int)

instance : Zero Q := ⟨ofInt 0⟩
instance : One Q := ⟨ofInt 1⟩
instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Neg Q := ⟨neg⟩
instance : Mul Q := ⟨mul⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

theorem den_pos (a : Q) : (0 : Int) < (a.d : Int) := Int.natCast_pos.mpr a.hd
theorem den_nonneg (a : Q) : (0 : Int) ≤ (a.d : Int) := Int.natCast_nonneg a.d

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hm

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  show a.n * (c.d : Int) ≤ c.n * (a.d : Int)
  have hb := den_pos b
  have h1 : a.n * (b.d : Int) * (c.d : Int) ≤ b.n * (a.d : Int) * (c.d : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (den_nonneg c)
  have h2 : b.n * (c.d : Int) * (a.d : Int) ≤ c.n * (b.d : Int) * (a.d : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (den_nonneg a)
  have h3 : a.n * (c.d : Int) * (b.d : Int) ≤ c.n * (a.d : Int) * (b.d : Int) := by grind
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  show a.n * (c.d : Int) < c.n * (a.d : Int)
  have h1 : a.n * (b.d : Int) * (c.d : Int) ≤ b.n * (a.d : Int) * (c.d : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (den_nonneg c)
  have h2 : b.n * (c.d : Int) * (a.d : Int) < c.n * (b.d : Int) * (a.d : Int) :=
    Int.mul_lt_mul_of_pos_right hbc (den_pos a)
  have h3 : a.n * (c.d : Int) * (b.d : Int) < c.n * (a.d : Int) * (b.d : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right h3 (den_nonneg b)

@[simp] theorem add_n (a b : Q) : (a + b).n = a.n * (b.d : Int) + b.n * (a.d : Int) := rfl
@[simp] theorem add_d (a b : Q) : (a + b).d = a.d * b.d := rfl
@[simp] theorem sub_n (a b : Q) : (a - b).n = a.n * (b.d : Int) + (-b.n) * (a.d : Int) := rfl
@[simp] theorem sub_d (a b : Q) : (a - b).d = a.d * b.d := rfl
@[simp] theorem mul_n (a b : Q) : (a * b).n = a.n * b.n := rfl
@[simp] theorem mul_d (a b : Q) : (a * b).d = a.d * b.d := rfl
@[simp] theorem sq_n (a : Q) : (sq a).n = a.n * a.n := rfl
@[simp] theorem sq_d (a : Q) : (sq a).d = a.d * a.d := rfl
@[simp] theorem ofInt_n (z : Int) : (ofInt z).n = z := rfl
@[simp] theorem ofInt_d (z : Int) : (ofInt z).d = 1 := rfl
@[simp] theorem ofFrac_n (n : Int) (d : Nat) (hd : 0 < d) : (ofFrac n d hd).n = n := rfl
@[simp] theorem ofFrac_d (n : Int) (d : Nat) (hd : 0 < d) : (ofFrac n d hd).d = d := rfl

end Q

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := Q.int_sq_nonneg x

/-! ## Theorem 1: Degree-3 Operator Receiver Inequality (Theorem 2, Lemma 1) -/

/-- For every rational s ≥ 1 (representing s = √r for r ≥ 1),
    4 (s - 1)^2 ≤ s^2 (s^2 - 1)^2.
    Dividing by 4 s^2 > 0 yields (1 - 1/√r)^2 ≤ (1/4) r (r - 1)^2 for all r ≥ 1. -/
theorem degree3_receiver_bound (s : Q) (hs : Q.ofInt 1 ≤ s) :
    Q.ofInt 4 * Q.sq (s - Q.ofInt 1) ≤ Q.sq s * Q.sq (Q.sq s - Q.ofInt 1) := by
  have hsd : (0 : Int) < (s.d : Int) := Q.den_pos s
  have hsn : (s.d : Int) ≤ s.n := by
    have : (1 : Int) * (s.d : Int) ≤ s.n * 1 := hs
    omega
  have ha : (s.d : Int) * (s.d : Int) ≤ s.n * s.n :=
    Int.mul_le_mul hsn hsn (by omega) (by omega)
  have hb : (2 * (s.d : Int)) * (2 * (s.d : Int)) ≤ (s.n + (s.d : Int)) * (s.n + (s.d : Int)) :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hc : ((s.d : Int) * (s.d : Int)) * ((2 * (s.d : Int)) * (2 * (s.d : Int))) ≤
            (s.n * s.n) * ((s.n + (s.d : Int)) * (s.n + (s.d : Int))) :=
    Int.mul_le_mul ha hb (sq_nonneg _) (sq_nonneg _)
  have hfac : 0 ≤ (s.n - (s.d : Int)) * (s.n - (s.d : Int)) := sq_nonneg _
  have hmul := Int.mul_le_mul_of_nonneg_right hc hfac
  have hd2 : 0 ≤ (s.d : Int) * (s.d : Int) := sq_nonneg _
  have hfinal := Int.mul_le_mul_of_nonneg_right hmul hd2
  show (Q.ofInt 4 * Q.sq (s - Q.ofInt 1)).n * ((Q.sq s * Q.sq (Q.sq s - Q.ofInt 1)).d : Int) ≤
       (Q.sq s * Q.sq (Q.sq s - Q.ofInt 1)).n * ((Q.ofInt 4 * Q.sq (s - Q.ofInt 1)).d : Int)
  simp only [Q.mul_n, Q.mul_d, Q.sq_n, Q.sq_d, Q.sub_n, Q.sub_d, Q.ofInt_n, Q.ofInt_d,
             Int.natCast_mul, Int.natCast_one]
  grind

/-! ## Theorem 2: Overflow Flag Inequality (Theorem 2, Lemma 1) -/

/-- For every rational r ≥ 1, (r - 1)^2 ≤ r (r - 1)^2.
    Combined with 0 ≤ r (r - 1)^2 for 0 ≤ r ≤ 1, yields ((r - 1)_+)^2 ≤ r (r - 1)^2 for all r ≥ 0. -/
theorem overflow_flag_bound (r : Q) (hr : Q.ofInt 1 ≤ r) :
    Q.sq (r - Q.ofInt 1) ≤ r * Q.sq (r - Q.ofInt 1) := by
  have hrn : (r.d : Int) ≤ r.n := by
    have : (1 : Int) * (r.d : Int) ≤ r.n * 1 := hr
    omega
  have hsq : 0 ≤ (r.n - (r.d : Int)) * (r.n - (r.d : Int)) := sq_nonneg _
  have h1 : (r.n - (r.d : Int)) * (r.n - (r.d : Int)) * (r.d : Int) ≤
            r.n * ((r.n - (r.d : Int)) * (r.n - (r.d : Int))) := by
    have := Int.mul_le_mul_of_nonneg_left hrn hsq
    grind
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (sq_nonneg (r.d : Int))
  show (Q.sq (r - Q.ofInt 1)).n * ((r * Q.sq (r - Q.ofInt 1)).d : Int) ≤
       (r * Q.sq (r - Q.ofInt 1)).n * ((Q.sq (r - Q.ofInt 1)).d : Int)
  simp only [Q.mul_n, Q.mul_d, Q.sq_n, Q.sq_d, Q.sub_n, Q.sub_d, Q.ofInt_n, Q.ofInt_d,
             Int.natCast_mul, Int.natCast_one]
  grind

/-! ## Theorem 3: Pre-Mollifier Quadratic Shift (Theorem 1, Step 1.2) -/

/-- For all rationals y and t with -1/4 ≤ t ≤ 1/4:
      2 (y + t)^2 - (3/2) y^2 + 3/8 ≥ 0.
    Proof identity: 2(y+t)^2 - (3/2)y^2 + 3/8 = (1/2)(y + 4t)^2 + 6(1/16 - t^2) ≥ 0. -/
theorem mollifier_quadratic_shift (y t : Q)
    (ht_lo : Q.ofFrac (-1) 4 (by omega) ≤ t)
    (ht_hi : t ≤ Q.ofFrac 1 4 (by omega)) :
    Q.ofInt 0 ≤
      Q.ofInt 2 * Q.sq (y + t) - Q.ofFrac 3 2 (by omega) * Q.sq y + Q.ofFrac 3 8 (by omega) := by
  have hlo : -(t.d : Int) ≤ 4 * t.n := by
    have : (-1 : Int) * (t.d : Int) ≤ t.n * 4 := ht_lo
    omega
  have hhi : 4 * t.n ≤ (t.d : Int) := by
    have : t.n * 4 ≤ (1 : Int) * (t.d : Int) := ht_hi
    omega
  have ht2 : 0 ≤ ((t.d : Int) - 4 * t.n) * ((t.d : Int) + 4 * t.n) :=
    Int.mul_nonneg (by omega) (by omega)
  have hsq1 : 0 ≤ (y.n * (t.d : Int) + 4 * t.n * (y.d : Int)) *
                  (y.n * (t.d : Int) + 4 * t.n * (y.d : Int)) := sq_nonneg _
  have hsq2 : 0 ≤ 3 * (((t.d : Int) - 4 * t.n) * ((t.d : Int) + 4 * t.n)) *
                  ((y.d : Int) * (y.d : Int)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) ht2) (sq_nonneg _)
  have hsum : 0 ≤ 2 * ((y.d : Int) * (y.d : Int)) *
                  (4 * ((y.n * (t.d : Int) + 4 * t.n * (y.d : Int)) *
                        (y.n * (t.d : Int) + 4 * t.n * (y.d : Int))) +
                   3 * (((t.d : Int) - 4 * t.n) * ((t.d : Int) + 4 * t.n)) *
                        ((y.d : Int) * (y.d : Int))) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg _)) (by omega)
  show (Q.ofInt 0).n * ((Q.ofInt 2 * Q.sq (y + t) - Q.ofFrac 3 2 (by omega) * Q.sq y +
        Q.ofFrac 3 8 (by omega)).d : Int) ≤
       (Q.ofInt 2 * Q.sq (y + t) - Q.ofFrac 3 2 (by omega) * Q.sq y +
        Q.ofFrac 3 8 (by omega)).n * ((Q.ofInt 0).d : Int)
  simp only [Q.add_n, Q.add_d, Q.sub_n, Q.sub_d, Q.mul_n, Q.mul_d, Q.sq_n, Q.sq_d,
             Q.ofInt_n, Q.ofInt_d, Q.ofFrac_n, Q.ofFrac_d, Int.natCast_mul, Int.natCast_one]
  grind

/-! ## Theorem 4: Hilbert Projection Duality Overlap Bound (Theorem 1, Step 1.3) -/

/-- If e ≥ 9/16 and 0 ≤ o ≤ 1/16, then 5(e - o) ≥ 4(e + o), i.e., r_f = (e - o)/(e + o) ≥ 4/5. -/
theorem hilbert_duality_overlap_bound (e o : Q)
    (he : Q.ofFrac 9 16 (by omega) ≤ e)
    (ho1 : o ≤ Q.ofFrac 1 16 (by omega)) :
    Q.ofInt 4 * (e + o) ≤ Q.ofInt 5 * (e - o) := by
  have hed : (0 : Int) < (e.d : Int) := Q.den_pos e
  have hod : (0 : Int) < (o.d : Int) := Q.den_pos o
  have he' : 9 * (e.d : Int) ≤ 16 * e.n := by
    have : (9 : Int) * (e.d : Int) ≤ e.n * 16 := he; omega
  have ho' : 16 * o.n ≤ (o.d : Int) := by
    have : o.n * 16 ≤ (1 : Int) * (o.d : Int) := ho1; omega
  have h1 : 9 * (o.n * (e.d : Int)) * 16 ≤ 9 * ((o.d : Int) * (e.d : Int)) := by
    have := Int.mul_le_mul_of_nonneg_right ho' (by omega : 0 ≤ 9 * (e.d : Int))
    grind
  have h2 : 9 * ((o.d : Int) * (e.d : Int)) ≤ 16 * (e.n * (o.d : Int)) := by
    have := Int.mul_le_mul_of_nonneg_right he' (by omega : 0 ≤ (o.d : Int))
    grind
  have hmain : 9 * (o.n * (e.d : Int)) ≤ e.n * (o.d : Int) := by omega
  have hd_pos : 0 < (e.d : Int) * (o.d : Int) := Int.mul_pos hed hod
  have hfinal := Int.mul_le_mul_of_nonneg_right hmain (Int.le_of_lt hd_pos)
  show (Q.ofInt 4 * (e + o)).n * ((Q.ofInt 5 * (e - o)).d : Int) ≤
       (Q.ofInt 5 * (e - o)).n * ((Q.ofInt 4 * (e + o)).d : Int)
  simp only [Q.add_n, Q.add_d, Q.sub_n, Q.sub_d, Q.mul_n, Q.mul_d,
             Q.ofInt_n, Q.ofInt_d, Int.natCast_mul, Int.natCast_one]
  grind

/-! ## Theorems 5–6: Theorem 1 Parameter Chain (Gaussian Channel Canonical Bounds) -/

/-- Physicality |1 - τ| ≤ y < τ automatically forces τ > 1/2. -/
theorem theorem1_tau_gt_half (tau y : Q)
    (hphys : Q.ofInt 1 - tau ≤ y)
    (hstrict : y < tau) :
    Q.ofFrac 1 2 (by omega) < tau := by
  have h1 : Q.ofInt 1 - tau < tau := Q.lt_of_le_of_lt hphys hstrict
  show (1 : Int) * (tau.d : Int) < tau.n * 2
  have h2 : ((1 : Int) * (tau.d : Int) + (-tau.n) * 1) * (tau.d : Int) < tau.n * (1 * (tau.d : Int)) := h1
  have h3 : ((1 : Int) * (tau.d : Int) - tau.n) * (tau.d : Int) < tau.n * (tau.d : Int) := by grind
  have h4 : (1 : Int) * (tau.d : Int) - tau.n < tau.n := Int.lt_of_mul_lt_mul_right h3 (Q.den_nonneg tau)
  omega

/-- Upper bound V = max(2, 2 y' / (τ^2 - y'^2)) ≤ 8 / (3 κ) where κ = 1 - y'/τ. -/
theorem theorem1_V_upper (tau yp : Q)
    (htau : Q.ofFrac 1 2 (by omega) < tau)
    (hyp_lo : Q.ofFrac 1 2 (by omega) * tau ≤ yp)
    (hyp_hi : yp < tau) :
    Q.ofInt 3 * yp ≤ Q.ofInt 4 * tau * (tau + yp) ∧
    Q.ofInt 3 * (tau - yp) ≤ Q.ofInt 4 * tau := by
  have htd := Q.den_pos tau
  have hyd := Q.den_pos yp
  have htn : (tau.d : Int) < 2 * tau.n := by
    have : (1 : Int) * (tau.d : Int) < tau.n * 2 := htau; omega
  have hy_lo : tau.n * (yp.d : Int) ≤ 2 * yp.n * (tau.d : Int) := by
    have : (1 * tau.n) * (yp.d : Int) ≤ yp.n * (2 * (tau.d : Int)) := hyp_lo; grind
  have hy_hi : yp.n * (tau.d : Int) < tau.n * (yp.d : Int) := hyp_hi
  have htn_pos : 0 < tau.n := by omega
  have hyn_pos : 0 < yp.n := by
    have hpos : 0 < tau.n * (yp.d : Int) := Int.mul_pos htn_pos hyd
    have hpos2 : 0 < 2 * yp.n * (tau.d : Int) := by omega
    by_cases h : 0 < yp.n
    · exact h
    · have h1 : 2 * yp.n * (tau.d : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Q.den_nonneg tau)
      omega
  constructor
  · have hsum_pos : 0 ≤ tau.n * (yp.d : Int) + yp.n * (tau.d : Int) := by
      have := Int.mul_pos htn_pos hyd
      have := Int.mul_pos hyn_pos htd
      omega
    have hstep1 : 2 * (tau.n * (yp.d : Int) + yp.n * (tau.d : Int)) * (tau.d : Int) ≤
                  4 * tau.n * (tau.n * (yp.d : Int) + yp.n * (tau.d : Int)) := by
      have := Int.mul_le_mul_of_nonneg_right (by omega : 2 * (tau.d : Int) ≤ 4 * tau.n) hsum_pos
      grind
    have hstep2 : 3 * yp.n * ((tau.d : Int) * (tau.d : Int)) ≤
                  2 * (tau.n * (yp.d : Int) + yp.n * (tau.d : Int)) * (tau.d : Int) := by
      have hsub : 3 * (yp.n * (tau.d : Int)) ≤ 2 * (tau.n * (yp.d : Int) + yp.n * (tau.d : Int)) := by omega
      have := Int.mul_le_mul_of_nonneg_right hsub (Q.den_nonneg tau)
      grind
    have htot := Int.le_trans hstep2 hstep1
    have hfinal := Int.mul_le_mul_of_nonneg_right htot (Q.den_nonneg yp)
    show (Q.ofInt 3 * yp).n * ((Q.ofInt 4 * tau * (tau + yp)).d : Int) ≤
         (Q.ofInt 4 * tau * (tau + yp)).n * ((Q.ofInt 3 * yp).d : Int)
    simp only [Q.add_n, Q.add_d, Q.mul_n, Q.mul_d, Q.ofInt_n, Q.ofInt_d,
               Int.natCast_mul, Int.natCast_one]
    grind
  · have h1 : 3 * (tau.n * (yp.d : Int) - yp.n * (tau.d : Int)) ≤ 4 * (tau.n * (yp.d : Int)) := by
      have := Int.mul_pos htn_pos hyd
      have := Int.mul_pos hyn_pos htd
      omega
    have hfinal := Int.mul_le_mul_of_nonneg_right h1 (Q.den_nonneg tau)
    show (Q.ofInt 3 * (tau - yp)).n * ((Q.ofInt 4 * tau).d : Int) ≤
         (Q.ofInt 4 * tau).n * ((Q.ofInt 3 * (tau - yp)).d : Int)
    simp only [Q.sub_n, Q.sub_d, Q.mul_n, Q.mul_d, Q.ofInt_n, Q.ofInt_d,
               Int.natCast_mul, Int.natCast_one]
    grind

/-- Complete integer-cleared parameter chain of Theorem 1 (valid over ALL rationals by clearing
    a common positive denominator q > 0: write τ = T/q, y' = Y/q, V = W/q with q > 0).
    Proves simultaneously:
      (1) 1/8 ≤ α ≤ 1/2
      (2) 0 < λ < α ≤ 1/2
      (3) 3/8 ≤ D ≤ 1
      (4) 1 - 2 u D ≥ (3/8) κ > 0
      (5) (3/32) κ ≤ δ_0 ≤ 1/4
      (6) 2 α + δ' < D ≤ 1. -/
theorem theorem1_core_chain (q T Y W : Int)
    (hq : 0 < q)
    (hT : q < 2 * T)
    (hY_lo : T ≤ 2 * Y)
    (hY_hi : Y < T)
    (hphys2 : T - q ≤ Y)
    (hW_lo : 2 * q ≤ W)
    (hW_cond : 2 * Y * q * q ≤ W * (T * T - Y * Y)) :
    (T * W ≤ 2 * (Y * W + q * q) ∧ Y * W + q * q ≤ 2 * T * W) ∧
    (T * T * W < (Y * W + q * q) * (W + Y)) ∧
    (3 * T * Y * W ≤ 2 * (Y * Y * W + Y * q * q + T * T * W) ∧
     Y * Y * W + Y * q * q + T * T * W ≤ 4 * T * Y * W) ∧
    (3 * T * W * (T - Y) ≤ 4 * (T * T * W - Y * Y * W - Y * q * q)) ∧
    (3 * Y * W * (T - Y) ≤ 4 * (T * T * W - Y * Y * W - Y * q * q) ∧
     T * T * W - Y * Y * W - Y * q * q ≤ 2 * T * Y * W) ∧
    (0 < T * T * W - Y * Y * W - Y * q * q) := by
  have hT_pos : 0 < T := by omega
  have hY_pos : 0 < Y := by omega
  have hW_pos : 0 < W := by omega
  have hTW_pos : 0 < T * W := Int.mul_pos hT_pos hW_pos
  have hq2_pos : 0 < q * q := Int.mul_pos hq hq
  have hTY_sum : 3 * T ≤ 2 * (T + Y) := by omega
  have hTY_diff : 0 < T - Y := by omega
  have hprod_lo : 3 * T * (T - Y) ≤ 2 * (T * T - Y * Y) := by
    have := Int.mul_le_mul_of_nonneg_right hTY_sum (Int.le_of_lt hTY_diff)
    grind
  have hWprod_lo : 3 * T * W * (T - Y) ≤ 2 * W * (T * T - Y * Y) := by
    have := Int.mul_le_mul_of_nonneg_right hprod_lo (Int.le_of_lt hW_pos)
    grind
  have hbound4 : 3 * T * W * (T - Y) ≤ 4 * (T * T * W - Y * Y * W - Y * q * q) := by
    have : 2 * W * (T * T - Y * Y) ≤ 4 * (T * T * W - Y * Y * W - Y * q * q) := by grind
    exact Int.le_trans hWprod_lo this
  have hpos_num : 0 < T * T * W - Y * Y * W - Y * q * q := by
    have h3TW : 0 < 3 * (T * W) := Int.mul_pos (by omega) hTW_pos
    have h3TWd : 0 < 3 * (T * W) * (T - Y) := Int.mul_pos h3TW hTY_diff
    grind
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, hbound4, ⟨?_, ?_⟩, hpos_num⟩
  · have h1 : T * W ≤ 2 * Y * W := Int.mul_le_mul_of_nonneg_right hY_lo (Int.le_of_lt hW_pos)
    grind
  · have h1 : Y * W ≤ T * W := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hW_pos)
    have h2 : q * q ≤ T * W := by
      have hc := Int.mul_le_mul (by omega : q ≤ 2 * T) hW_lo (by omega) (by omega)
      grind
    grind
  · have h_id : (Y * W + q * q) * (W + Y) - T * T * W =
                ((q + Y) * (q + Y) - T * T) * W + Y * ((W - q) * (W - q)) := by grind
    have h_phys_sq : 0 ≤ (q + Y) * (q + Y) - T * T := by
      have hc := Int.mul_nonneg (by omega : 0 ≤ q + Y - T) (by omega : 0 ≤ q + Y + T)
      grind
    have h_wmq : 0 < (W - q) * (W - q) := Int.mul_pos (by omega) (by omega)
    have h_t1 : 0 ≤ ((q + Y) * (q + Y) - T * T) * W := Int.mul_nonneg h_phys_sq (Int.le_of_lt hW_pos)
    have h_t2 : 0 < Y * ((W - q) * (W - q)) := Int.mul_pos hY_pos h_wmq
    omega
  · have hsq : 0 ≤ (T - Y) * (T - Y) := sq_nonneg _
    have h1 : 2 * (T * Y) ≤ T * T + Y * Y := by grind
    have h2 : 2 * (T * Y) * W ≤ (T * T + Y * Y) * W :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hW_pos)
    have h3 : 0 < Y * (q * q) := Int.mul_pos hY_pos hq2_pos
    have h4 : 0 < T * Y * W := Int.mul_pos (Int.mul_pos hT_pos hY_pos) hW_pos
    grind
  · have h1 : Y * W + q * q ≤ 2 * T * W := by
      have ha : Y * W ≤ T * W := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hW_pos)
      have hb : q * q ≤ T * W := by
        have hc := Int.mul_le_mul (by omega : q ≤ 2 * T) hW_lo (by omega) (by omega)
        grind
      grind
    have h2 : Y * (Y * W + q * q) ≤ Y * (2 * T * W) :=
      Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hY_pos)
    have h3 : T * T * W ≤ 2 * T * Y * W := by
      have := Int.mul_le_mul_of_nonneg_right hY_lo (Int.le_of_lt hTW_pos)
      grind
    grind
  · have h1 : 3 * Y * W * (T - Y) ≤ 3 * T * W * (T - Y) := by
      have := Int.mul_le_mul_of_nonneg_right (by omega : 3 * Y ≤ 3 * T)
        (Int.mul_nonneg (Int.le_of_lt hW_pos) (Int.le_of_lt hTY_diff))
      grind
    exact Int.le_trans h1 hbound4
  · have h1 : T * T * W ≤ 2 * T * Y * W := by
      have := Int.mul_le_mul_of_nonneg_right hY_lo (Int.le_of_lt hTW_pos)
      grind
    have h2 : 0 ≤ Y * Y * W := Int.mul_nonneg (sq_nonneg Y) (Int.le_of_lt hW_pos)
    have h3 : 0 ≤ Y * (q * q) := Int.mul_nonneg (Int.le_of_lt hY_pos) (Int.le_of_lt hq2_pos)
    grind

/-! ## Theorem 7: Half-Disk Poisson Kernel Positivity & Diameter Lower Bound (Theorem 1, Step 1.4) -/

/-- Exact positivity identity for P_diam(x + i y, t) on the half-disk D_+^A:
      (A^2 - t x)^2 + t^2 y^2 - A^2 ((t - x)^2 + y^2) = (A^2 - t^2)(A^2 - x^2 - y^2) > 0. -/
theorem half_disk_poisson_positivity (A x y t : Int)
    (hu : x * x + y * y < A * A)
    (ht : t * t < A * A) :
    A * A * ((t - x) * (t - x) + y * y) < (A * A - t * x) * (A * A - t * x) + (t * t) * (y * y) := by
  have h1 : 0 < A * A - x * x - y * y := by omega
  have h2 : 0 < A * A - t * t := by omega
  have hprod : 0 < (A * A - t * t) * (A * A - x * x - y * y) := Int.mul_pos h2 h1
  grind

/-- Exact diameter kernel lower bound on t ∈ [10, A/3] for A ≥ 400, |x| ≤ 2, 4/5 ≤ y ≤ 4:
      (1) (t - x)^2 + y^2 ≤ (8/5) t^2     (so 1/((t-x)^2 + y^2) ≥ 5/(8 t^2))
      (2) (A^2 - t x)^2 + t^2 y^2 ≥ 6 A^2 t^2  (so A^2/((A^2-tx)^2 + t^2 y^2) ≤ 1/(6 t^2))
    Subtracting gives 5/8 - 1/6 = 11/24, hence P_diam(x+iy, t) ≥ 11 y / (24 π t^2). -/
theorem half_disk_poisson_lower_bound (q A x y t : Int)
    (hq : 0 < q)
    (hx_lo : -2 * q ≤ x) (hx_hi : x ≤ 2 * q)
    (hy_lo : 4 * q ≤ 5 * y) (hy_hi : y ≤ 4 * q)
    (ht_lo : 10 * q ≤ t) (ht_hi : 3 * t ≤ A) :
    5 * ((t - x) * (t - x) + y * y) ≤ 8 * (t * t) ∧
    6 * (A * A) * (t * t) ≤ (A * A - t * x) * (A * A - t * x) + (t * t) * (y * y) := by
  have ht_pos : 0 < t := by omega
  have hA_pos : 0 < A := by omega
  constructor
  · have htx_lo : 0 ≤ t - x := by omega
    have htx_hi : t - x ≤ t + 2 * q := by omega
    have hsq1 : (t - x) * (t - x) ≤ (t + 2 * q) * (t + 2 * q) :=
      Int.mul_le_mul htx_hi htx_hi htx_lo (by omega)
    have hsq2 : y * y ≤ (4 * q) * (4 * q) :=
      Int.mul_le_mul hy_hi hy_hi (by omega) (by omega)
    have hfac : 0 ≤ (3 * t + 10 * q) * (t - 10 * q) := Int.mul_nonneg (by omega) (by omega)
    grind
  · have htx_ub : t * x ≤ t * (2 * q) := Int.mul_le_mul_of_nonneg_left hx_hi (by omega)
    have h2qt : 6 * (t * (2 * q)) ≤ A * A := by
      have h1 : 3 * (4 * q * t) ≤ 4 * q * A := by
        have := Int.mul_le_mul_of_nonneg_left ht_hi (by omega : 0 ≤ 4 * q)
        grind
      have h2 : 4 * q * A ≤ A * A := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      grind
    have hbase_lo : 5 * (A * A) ≤ 6 * (A * A - t * x) := by grind
    have h5A2_nn : 0 ≤ 5 * (A * A) := Int.mul_nonneg (by omega) (sq_nonneg A)
    have hsq_lo : (5 * (A * A)) * (5 * (A * A)) ≤ (6 * (A * A - t * x)) * (6 * (A * A - t * x)) :=
      Int.mul_le_mul hbase_lo hbase_lo h5A2_nn (by omega)
    have h9t2 : 9 * (t * t) ≤ A * A := by
      have := Int.mul_le_mul ht_hi ht_hi (by omega) (by omega)
      grind
    have h25 : 216 * (A * A) * (t * t) ≤ 25 * ((A * A) * (A * A)) := by
      have h1 := Int.mul_le_mul_of_nonneg_left h9t2 (Int.mul_nonneg (by omega : (0 : Int) ≤ 25) (sq_nonneg A))
      have h2 : 0 ≤ (A * A) * (t * t) := Int.mul_nonneg (sq_nonneg A) (sq_nonneg t)
      grind
    have hty_nn : 0 ≤ (t * t) * (y * y) := Int.mul_nonneg (sq_nonneg t) (sq_nonneg y)
    grind

/-! ## Theorem 8: Central Binomial Bounds for Weyl Kernel L^1 Norm (Theorem 2, Lemma 2) -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def centralBinom (k : Nat) : Nat := choose (2 * k) k

private theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by simp [fact]
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private theorem choose_gt_zero : ∀ n k : Nat, n < k → choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_gt_zero n k (by omega), choose_gt_zero n (k + 1) (by omega)]
  | _, 0, h => by omega

private theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose]
    rw [choose_self n, choose_gt_zero n (n + 1) (by omega)]

private theorem choose_mul_fact : ∀ n k : Nat, k ≤ n → choose n k * (fact k * fact (n - k)) = fact n
  | n, 0, _ => by simp [choose, fact]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    by_cases hkn : k = n
    · subst hkn
      simp [choose_self, fact]
    · have hlt : k + 1 ≤ n := by omega
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub]
      simp only [choose]
      have ih1 := choose_mul_fact n k (by omega)
      have ih2 := choose_mul_fact n (k + 1) hlt
      have hf1 : fact (k + 1) = (k + 1) * fact k := rfl
      have hf2 : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        rw [hsub2, fact]
      have hf3 : fact (n + 1) = (n + 1) * fact n := rfl
      rw [Nat.add_mul, hf3]
      have t1 : choose n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
        rw [hf1]
        have : choose n k * ((k + 1) * fact k * fact (n - k)) =
               (k + 1) * (choose n k * (fact k * fact (n - k))) := by grind
        rw [this, ih1]
      have t2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
        rw [hf2]
        have : choose n (k + 1) * (fact (k + 1) * ((n - k) * fact (n - (k + 1)))) =
               (n - k) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by grind
        rw [this, ih2]
      rw [t1, t2]
      have : (k + 1) * fact n + (n - k) * fact n = ((k + 1) + (n - k)) * fact n := by grind
      rw [this]
      have : (k + 1) + (n - k) = n + 1 := by omega
      rw [this]

/-- Exact central binomial recurrence: (k + 1) * C(2k+2, k+1) = (4k + 2) * C(2k, k). -/
theorem centralBinom_succ (k : Nat) :
    (k + 1) * centralBinom (k + 1) = (4 * k + 2) * centralBinom k := by
  unfold centralBinom
  have h1 := choose_mul_fact (2 * k) k (by omega)
  have h2 := choose_mul_fact (2 * (k + 1)) (k + 1) (by omega)
  have hsub1 : 2 * k - k = k := by omega
  have hsub2 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h2k2] at h2
  have hfact2 : fact (2 * k + 2) = (2 * k + 2) * ((2 * k + 1) * fact (2 * k)) := by
    simp [fact]
  rw [hfact2, ← h1] at h2
  have hfk1 : fact (k + 1) = (k + 1) * fact k := rfl
  rw [hfk1] at h2
  have hpos : 0 < (k + 1) * (fact k * fact k) :=
    Nat.mul_pos (Nat.succ_pos k) (Nat.mul_pos (fact_pos k) (fact_pos k))
  have hl : choose (2 * k + 2) (k + 1) * (((k + 1) * fact k) * ((k + 1) * fact k)) =
            ((k + 1) * choose (2 * k + 2) (k + 1)) * ((k + 1) * (fact k * fact k)) := by grind
  have hr : (2 * k + 2) * ((2 * k + 1) * (choose (2 * k) k * (fact k * fact k))) =
            ((4 * k + 2) * choose (2 * k) k) * ((k + 1) * (fact k * fact k)) := by grind
  rw [hl, hr] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos h2

/-- Lower bound for all k ∈ ℕ: 16^k ≤ (4k + 1) * C(2k, k)^2,
    proving ||h_{2k}||_1 = 2 √(4^k / C(2k,k)) ≤ 2 √2 (2k + 1)^{1/4}. -/
theorem central_binomial_lower : ∀ k : Nat, 16 ^ k ≤ (4 * k + 1) * (centralBinom k * centralBinom k)
  | 0 => by simp [centralBinom, choose]
  | k + 1 => by
    have ih := central_binomial_lower k
    have hrec := centralBinom_succ k
    have hrec_sq : (k + 1) * (k + 1) * (centralBinom (k + 1) * centralBinom (k + 1)) =
                   (4 * k + 2) * (4 * k + 2) * (centralBinom k * centralBinom k) := by grind
    have hpoly : 16 * ((k + 1) * (k + 1)) * (4 * k + 1) ≤ (4 * (k + 1) + 1) * ((4 * k + 2) * (4 * k + 2)) := by
      grind
    have hpow : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 16 ^ (k + 1) * ((k + 1) * (k + 1)) ≤
              (16 * ((k + 1) * (k + 1)) * (4 * k + 1)) * (centralBinom k * centralBinom k) := by
      rw [hpow]
      have hmul := Nat.mul_le_mul_left (16 * ((k + 1) * (k + 1))) ih
      have hl : 16 * 16 ^ k * ((k + 1) * (k + 1)) = 16 * ((k + 1) * (k + 1)) * 16 ^ k := by
        rw [Nat.mul_assoc, Nat.mul_comm (16 ^ k) ((k + 1) * (k + 1)), ← Nat.mul_assoc]
      have hr : 16 * ((k + 1) * (k + 1)) * ((4 * k + 1) * (centralBinom k * centralBinom k)) =
                (16 * ((k + 1) * (k + 1)) * (4 * k + 1)) * (centralBinom k * centralBinom k) :=
        (Nat.mul_assoc _ _ _).symm
      rw [hl, ← hr]
      exact hmul
    have h2 : (16 * ((k + 1) * (k + 1)) * (4 * k + 1)) * (centralBinom k * centralBinom k) ≤
              ((4 * (k + 1) + 1) * ((4 * k + 2) * (4 * k + 2))) * (centralBinom k * centralBinom k) :=
      Nat.mul_le_mul_right (centralBinom k * centralBinom k) hpoly
    have h3 : ((4 * (k + 1) + 1) * ((4 * k + 2) * (4 * k + 2))) * (centralBinom k * centralBinom k) =
              ((4 * (k + 1) + 1) * (centralBinom (k + 1) * centralBinom (k + 1))) * ((k + 1) * (k + 1)) := by
      rw [Nat.mul_assoc (4 * (k + 1) + 1), ← hrec_sq]
      grind
    exact Nat.le_of_mul_le_mul_right (h3 ▸ Nat.le_trans h1 h2) (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))

/-- Upper bound for all k ∈ ℕ: (2k + 1) * C(2k, k)^2 ≤ 16^k,
    proving ||h_{2k+1}||_1 = √(2π (2k+1) C(2k,k) / 4^k) ≤ 2 √2 (2k + 2)^{1/4}. -/
theorem central_binomial_upper : ∀ k : Nat, (2 * k + 1) * (centralBinom k * centralBinom k) ≤ 16 ^ k
  | 0 => by simp [centralBinom, choose]
  | k + 1 => by
    have ih := central_binomial_upper k
    have hrec := centralBinom_succ k
    have hrec_sq : (k + 1) * (k + 1) * (centralBinom (k + 1) * centralBinom (k + 1)) =
                   (4 * k + 2) * (4 * k + 2) * (centralBinom k * centralBinom k) := by grind
    have hpoly : (2 * (k + 1) + 1) * ((4 * k + 2) * (4 * k + 2)) ≤ 16 * ((k + 1) * (k + 1)) * (2 * k + 1) := by
      grind
    have hpow : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h0 : ((2 * (k + 1) + 1) * (centralBinom (k + 1) * centralBinom (k + 1))) * ((k + 1) * (k + 1)) =
              ((2 * (k + 1) + 1) * ((4 * k + 2) * (4 * k + 2))) * (centralBinom k * centralBinom k) := by
      have ha : ((2 * (k + 1) + 1) * (centralBinom (k + 1) * centralBinom (k + 1))) * ((k + 1) * (k + 1)) =
                (2 * (k + 1) + 1) * (((k + 1) * (k + 1)) * (centralBinom (k + 1) * centralBinom (k + 1))) := by grind
      rw [ha, hrec_sq]
      grind
    have h1 : ((2 * (k + 1) + 1) * ((4 * k + 2) * (4 * k + 2))) * (centralBinom k * centralBinom k) ≤
              (16 * ((k + 1) * (k + 1)) * (2 * k + 1)) * (centralBinom k * centralBinom k) :=
      Nat.mul_le_mul_right (centralBinom k * centralBinom k) hpoly
    have h2 : (16 * ((k + 1) * (k + 1)) * (2 * k + 1)) * (centralBinom k * centralBinom k) ≤
              16 ^ (k + 1) * ((k + 1) * (k + 1)) := by
      rw [hpow]
      have hmul := Nat.mul_le_mul_left (16 * ((k + 1) * (k + 1))) ih
      have hl : (16 * ((k + 1) * (k + 1)) * (2 * k + 1)) * (centralBinom k * centralBinom k) =
                16 * ((k + 1) * (k + 1)) * ((2 * k + 1) * (centralBinom k * centralBinom k)) :=
        Nat.mul_assoc _ _ _
      have hr : 16 * 16 ^ k * ((k + 1) * (k + 1)) = 16 * ((k + 1) * (k + 1)) * 16 ^ k := by
        rw [Nat.mul_assoc, Nat.mul_comm (16 ^ k) ((k + 1) * (k + 1)), ← Nat.mul_assoc]
      rw [hl, hr]
      exact hmul
    exact Nat.le_of_mul_le_mul_right (h0 ▸ Nat.le_trans h1 h2) (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))

/-! ## Theorem 9: Complex Product-State Telescoping Induction (Theorem 2, Lemma 3) -/

namespace CQ

def cMulI (x y : Int × Int) : Int × Int := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def cSubI (x y : Int × Int) : Int × Int := (x.1 - y.1, x.2 - y.2)
def cNormI (x : Int × Int) : Int := x.1 * x.1 + x.2 * x.2

def cPowI (x : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => cMulI x (cPowI x n)

private theorem cNormI_nonneg (x : Int × Int) : 0 ≤ cNormI x := by
  unfold cNormI
  exact Int.add_nonneg (sq_nonneg x.1) (sq_nonneg x.2)

private theorem cNormI_mul (x y : Int × Int) : cNormI (cMulI x y) = cNormI x * cNormI y := by
  unfold cNormI cMulI
  grind

private theorem cNormI_pow_le (x : Int × Int) (q : Int) (hq : 0 < q) (hx : cNormI x ≤ q * q) :
    ∀ M : Nat, cNormI (cPowI x M) ≤ (q * q) ^ M
  | 0 => by simp [cPowI, cNormI]
  | M + 1 => by
    simp only [cPowI, cNormI_mul]
    rw [Int.pow_succ]
    have ih := cNormI_pow_le x q hq hx M
    have h1 := Int.mul_le_mul hx ih (cNormI_nonneg _) (sq_nonneg q)
    grind

private theorem weighted_add_norm_sq (m : Int) (u v : Int × Int) :
    m * cNormI (u.1 + v.1, u.2 + v.2) ≤ (m + 1) * cNormI u + m * (m + 1) * cNormI v := by
  have h1 : 0 ≤ (u.1 - m * v.1) * (u.1 - m * v.1) := sq_nonneg _
  have h2 : 0 ≤ (u.2 - m * v.2) * (u.2 - m * v.2) := sq_nonneg _
  unfold cNormI
  grind

/-- Exact integer-cleared complex telescoping: if a = (a1 + i a2)/q, b = (b1 + i b2)/q with
    |a|^2 ≤ 1 and |b|^2 ≤ 1, then for EVERY M ∈ ℕ:
      |a^M - b^M|^2 ≤ M^2 |a - b|^2. -/
theorem complex_telescoping_bound (a b : Int × Int) (q : Int) (hq : 0 < q)
    (ha : cNormI a ≤ q * q) (hb : cNormI b ≤ q * q) :
    ∀ M : Nat,
      cNormI (cSubI (cPowI a M) (cPowI b M)) ≤
        ((M : Int) * (M : Int)) * ((q * q) ^ (M - 1)) * cNormI (cSubI a b)
  | 0 => by simp [cPowI, cSubI, cNormI]
  | 1 => by
    simp only [cPowI, cMulI, cSubI, cNormI]
    grind
  | M + 2 => by
    have ih := complex_telescoping_bound a b q hq ha hb (M + 1)
    have hsub : M + 1 - 1 = M := by omega
    have hsub2 : M + 2 - 1 = M + 1 := by omega
    rw [hsub] at ih
    rw [hsub2]
    let u := cMulI a (cSubI (cPowI a (M + 1)) (cPowI b (M + 1)))
    let v := cMulI (cSubI a b) (cPowI b (M + 1))
    have hsplit : cSubI (cPowI a (M + 2)) (cPowI b (M + 2)) = (u.1 + v.1, u.2 + v.2) := by
      simp only [u, v, cPowI, cMulI, cSubI]
      ext <;> grind
    rw [hsplit]
    have hm_pos : (0 : Int) < ((M + 1 : Nat) : Int) := by omega
    have hcs := weighted_add_norm_sq ((M + 1 : Nat) : Int) u v
    have hnu : cNormI u ≤ (q * q) * ((((M + 1 : Nat) : Int) * ((M + 1 : Nat) : Int)) *
               ((q * q) ^ M) * cNormI (cSubI a b)) := by
      have : cNormI u = cNormI a * cNormI (cSubI (cPowI a (M + 1)) (cPowI b (M + 1))) := cNormI_mul _ _
      rw [this]
      exact Int.mul_le_mul ha ih (cNormI_nonneg _) (sq_nonneg q)
    have hnv : cNormI v ≤ cNormI (cSubI a b) * ((q * q) ^ (M + 1)) := by
      have : cNormI v = cNormI (cSubI a b) * cNormI (cPowI b (M + 1)) := cNormI_mul _ _
      rw [this]
      exact Int.mul_le_mul_of_nonneg_left (cNormI_pow_le b q hq hb (M + 1)) (cNormI_nonneg _)
    have hpow : (q * q) ^ (M + 1) = (q * q) ^ M * (q * q) := Int.pow_succ (q * q) M
    have h1 : (((M + 1 : Nat) : Int) + 1) * cNormI u ≤
              (((M + 1 : Nat) : Int) + 1) * (((M + 1 : Nat) : Int) * ((M + 1 : Nat) : Int)) *
              ((q * q) ^ (M + 1)) * cNormI (cSubI a b) := by
      have hm := Int.mul_le_mul_of_nonneg_left hnu (by omega : 0 ≤ ((M + 1 : Nat) : Int) + 1)
      have heq : (((M + 1 : Nat) : Int) + 1) *
                 ((q * q) * ((((M + 1 : Nat) : Int) * ((M + 1 : Nat) : Int)) *
                  ((q * q) ^ M) * cNormI (cSubI a b))) =
                 (((M + 1 : Nat) : Int) + 1) * (((M + 1 : Nat) : Int) * ((M + 1 : Nat) : Int)) *
                 ((q * q) ^ (M + 1)) * cNormI (cSubI a b) := by
        rw [hpow]
        grind
      exact heq ▸ hm
    have h2 : ((M + 1 : Nat) : Int) * (((M + 1 : Nat) : Int) + 1) * cNormI v ≤
              ((M + 1 : Nat) : Int) * (((M + 1 : Nat) : Int) + 1) *
              ((q * q) ^ (M + 1)) * cNormI (cSubI a b) := by
      have hfac_nn : 0 ≤ ((M + 1 : Nat) : Int) * (((M + 1 : Nat) : Int) + 1) :=
        Int.mul_nonneg (by omega) (by omega)
      have hm := Int.mul_le_mul_of_nonneg_left hnv hfac_nn
      have heq : ((M + 1 : Nat) : Int) * (((M + 1 : Nat) : Int) + 1) *
                 (cNormI (cSubI a b) * ((q * q) ^ (M + 1))) =
                 ((M + 1 : Nat) : Int) * (((M + 1 : Nat) : Int) + 1) *
                 ((q * q) ^ (M + 1)) * cNormI (cSubI a b) := by grind
      exact heq ▸ hm
    have hcast : ((M + 2 : Nat) : Int) = ((M + 1 : Nat) : Int) + 1 := by omega
    have hcomm : cNormI (u.1 + v.1, u.2 + v.2) * ((M + 1 : Nat) : Int) ≤
                 (((M + 2 : Nat) : Int) * ((M + 2 : Nat) : Int) * ((q * q) ^ (M + 1)) *
                   cNormI (cSubI a b)) * ((M + 1 : Nat) : Int) := by
      have htot := Int.le_trans hcs (Int.add_le_add h1 h2)
      have hr : (((M + 1 : Nat) : Int) + 1) * (((M + 1 : Nat) : Int) * ((M + 1 : Nat) : Int)) *
                  ((q * q) ^ (M + 1)) * cNormI (cSubI a b) +
                ((M + 1 : Nat) : Int) * (((M + 1 : Nat) : Int) + 1) *
                  ((q * q) ^ (M + 1)) * cNormI (cSubI a b) =
                (((M + 2 : Nat) : Int) * ((M + 2 : Nat) : Int) * ((q * q) ^ (M + 1)) *
                  cNormI (cSubI a b)) * ((M + 1 : Nat) : Int) := by
        rw [hcast]
        grind
      rw [Int.mul_comm]
      exact hr ▸ htot
    exact Int.le_of_mul_le_mul_right hcomm hm_pos

end CQ

/-! ## Theorem 10: Single-Pair Normalization Remainder (Theorem 2, Lemma 3) -/

/-- For all x, y ≥ 0 and s ≥ 1 with s^2 = (1 + x)(1 + y) (cleared denominator q > 0):
      (1) 0 ≤ 1 - 1/s ≤ (x + y)/2
      (2) 1 - (x + y)/2 ≤ 1/s ≤ 1 - (x + y)/2 + (3/8)(x + y)^2. -/
theorem single_pair_norm_remainder (q x y s : Int)
    (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : q ≤ s)
    (hsq : s * s = (q + x) * (q + y)) :
    (2 * (s - q) * q ≤ s * (x + y)) ∧
    (s * (2 * q - (x + y)) ≤ 2 * q * q) ∧
    (8 * q * q * q ≤ s * (8 * q * q - 4 * q * (x + y) + 3 * (x + y) * (x + y))) := by
  let t := x + y
  have ht : 0 ≤ t := by omega
  have hxy_nn : 0 ≤ x * y := Int.mul_nonneg hx hy
  have hamgm : 4 * (x * y) ≤ t * t := by
    have : 0 ≤ (x - y) * (x - y) := sq_nonneg _
    grind
  have hs_pos : 0 < s := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h4s2 : (2 * s) * (2 * s) ≤ (2 * q + t) * (2 * q + t) := by grind
    have h2s : 2 * s ≤ 2 * q + t := by
      by_cases h : 2 * s ≤ 2 * q + t
      · exact h
      · have : (2 * q + t) * (2 * q + t) < (2 * s) * (2 * s) :=
          Int.mul_lt_mul' (by omega) (by omega) (by omega) (by omega)
        omega
    have h1 : 2 * (s - q) ≤ t := by omega
    have h2 : 2 * (s - q) * q ≤ t * s :=
      Int.mul_le_mul h1 hs (by omega) ht
    grind
  · by_cases h2q : 2 * q ≤ t
    · have hneg : s * (2 * q - t) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have hpos : 0 ≤ 2 * q * q := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      exact Int.le_trans hneg hpos
    · have ht2_lt : t * t ≤ 4 * (q * q) := by
        have := Int.mul_le_mul (by omega : t ≤ 2 * q) (by omega : t ≤ 2 * q) ht (by omega)
        grind
      have h4s2 : 4 * (s * s) ≤ 4 * q * q + 4 * q * t + t * t := by grind
      have hsq_rhs : 0 ≤ (2 * q - t) * (2 * q - t) := sq_nonneg _
      have hprod : 4 * (s * (2 * q - t)) * (s * (2 * q - t)) ≤
                   (4 * q * q + 4 * q * t + t * t) * ((2 * q - t) * (2 * q - t)) := by
        have := Int.mul_le_mul_of_nonneg_right h4s2 hsq_rhs
        grind
      have h8q : 0 ≤ 8 * q * q - t * t := by
        have : 0 ≤ q * q := sq_nonneg q
        grind
      have hdiff : 0 ≤ (8 * q * q - t * t) * (t * t) :=
        Int.mul_nonneg h8q (sq_nonneg t)
      have hle : (s * (2 * q - t)) * (s * (2 * q - t)) ≤ (2 * q * q) * (2 * q * q) := by grind
      by_cases h : s * (2 * q - t) ≤ 2 * q * q
      · exact h
      · have hpos2q2 : 0 < 2 * q * q := Int.mul_pos (Int.mul_pos (by omega) hq) hq
        have : (2 * q * q) * (2 * q * q) < (s * (2 * q - t)) * (s * (2 * q - t)) :=
          Int.mul_lt_mul' (by omega) (by omega) (by omega) (by omega)
        omega
  · have hpoly_pos : 0 < 8 * q * q - 4 * q * t + 3 * t * t := by
      have h1 : 0 ≤ (3 * t - 2 * q) * (3 * t - 2 * q) := sq_nonneg _
      have h2 : 0 < 20 * (q * q) := Int.mul_pos (by omega) (Int.mul_pos hq hq)
      grind
    have hquad_nn : 0 ≤ 40 * q * q - 15 * q * t + 9 * t * t := by
      have h1 : 0 ≤ (6 * t - 5 * q) * (6 * t - 5 * q) := sq_nonneg _
      have h2 : 0 ≤ 135 * (q * q) := Int.mul_nonneg (by omega) (sq_nonneg q)
      grind
    have hqt3_nn : 0 ≤ q * (t * (t * t)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg ht (sq_nonneg t))
    have hterm_nn : 0 ≤ q * (t * (t * t)) * (40 * q * q - 15 * q * t + 9 * t * t) :=
      Int.mul_nonneg hqt3_nn hquad_nn
    have hs2_ge : q * q + q * t ≤ s * s := by grind
    have hmul := Int.mul_le_mul_of_nonneg_right hs2_ge (sq_nonneg (8 * q * q - 4 * q * t + 3 * t * t))
    have hsq_ineq : (8 * q * q * q) * (8 * q * q * q) ≤
                    (s * (8 * q * q - 4 * q * t + 3 * t * t)) *
                    (s * (8 * q * q - 4 * q * t + 3 * t * t)) := by grind
    by_cases h : 8 * q * q * q ≤ s * (8 * q * q - 4 * q * t + 3 * t * t)
    · exact h
    · have hpos_lhs : 0 < s * (8 * q * q - 4 * q * t + 3 * t * t) := Int.mul_pos hs_pos hpoly_pos
      have : (s * (8 * q * q - 4 * q * t + 3 * t * t)) * (s * (8 * q * q - 4 * q * t + 3 * t * t)) <
             (8 * q * q * q) * (8 * q * q * q) :=
        Int.mul_lt_mul' (by omega) (by omega) (by omega) (by omega)
      omega

/-! ## Theorem 11: Single-Pair Cubic & Quartic Error Envelopes (Theorem 2, Lemma 3) -/

/-- For all integers x, y:
      ((1/2) x^2 y + (3/4) x y^2 + (1/6) y^3)^2 ≤ (x^2 + y^2)^3
    (cleared by 12^2 = 144). -/
theorem single_pair_cubic_envelope (x y : Int) :
    (6 * x * x * y + 9 * x * y * y + 2 * y * y * y) *
    (6 * x * x * y + 9 * x * y * y + 2 * y * y * y) ≤
    144 * ((x * x + y * y) * (x * x + y * y) * (x * x + y * y)) := by
  have hx2 : 0 ≤ x * x := sq_nonneg x
  have hy2 : 0 ≤ y * y := sq_nonneg y
  have h1 : 0 ≤ (x * x) * ((x * x) * (x * x)) := Int.mul_nonneg hx2 (Int.mul_nonneg hx2 hx2)
  have h2 : 0 ≤ (x * x) * (x * x) * (y * y) := Int.mul_nonneg (Int.mul_nonneg hx2 hx2) hy2
  have h3 : 0 ≤ (x * x) * ((y * y) * (y * y)) := Int.mul_nonneg hx2 (Int.mul_nonneg hy2 hy2)
  have h4 : 0 ≤ (y * y) * ((y * y) * (y * y)) := Int.mul_nonneg hy2 (Int.mul_nonneg hy2 hy2)
  have h5 : 0 ≤ (x * x * y - x * y * y) * (x * x * y - x * y * y) := sq_nonneg _
  have h6 : 0 ≤ (x * y * y - y * y * y) * (x * y * y - y * y * y) := sq_nonneg _
  grind

/-- For all integers x, y:
      (5/8) x^4 + (1/2) x^2 ((1/2) x^2 + (3/2) y^2) + (1/4) x^2 y^2 + (1/2)((3/2)(x^2+y^2))^2
      ≤ 2 (x^2 + y^2)^2   (cleared by 8). -/
theorem single_pair_quartic_envelope (x y : Int) :
    5 * (x * x) * (x * x) + 2 * (x * x) * (x * x + 3 * (y * y)) +
    2 * (x * x) * (y * y) + 9 * (x * x + y * y) * (x * x + y * y) ≤
    16 * (x * x + y * y) * (x * x + y * y) := by
  have h1 : 0 ≤ (x * x) * (y * y) := Int.mul_nonneg (sq_nonneg x) (sq_nonneg y)
  have h2 : 0 ≤ (y * y) * (y * y) := Int.mul_nonneg (sq_nonneg y) (sq_nonneg y)
  grind

/-! ## Theorem 12: Dimension-Free CHSH Parameter Pinning (Theorem 3) -/

/-- Exact integer-cleared CHSH parameter pinning (common denominator q > 0: write
    δ = D/q, g^2 = G/q, a = A/q, b = B/q; with d = a - b, γ = 2g^2 - (a+b),
    B_op = 5/2, μ = 4γ/25, τ = g^2/d, y = (a+b-g^2)/d):
      (1) δ ≤ d ≤ 2
      (2) μ ≥ (4/25) δ   (i.e. γ ≥ δ)
      (3) 1/2 < τ ≤ 1/μ  (cleared: d < 2 g^2 and 4 γ g^2 ≤ 25 d q)
      (4) |1 - τ| ≤ y < τ
      (5) (τ - y)/τ = γ/g^2 ≥ δ/2. -/
theorem chsh_parameter_pinning (q D G A B : Int)
    (hq : 0 < q)
    (hD_pos : 0 < D)
    (hB_nn : 0 ≤ B)
    (hA_ge : G ≤ A)
    (hAB_le : A + B ≤ 2 * q)
    (hgap : D ≤ 2 * G - (A + B)) :
    let d := A - B
    let gamma := 2 * G - (A + B)
    (D ≤ d ∧ d ≤ 2 * q) ∧
    (D ≤ gamma) ∧
    (d < 2 * G ∧ 4 * G * gamma ≤ 25 * d * q) ∧
    (d - G ≤ A + B - G ∧ G - d ≤ A + B - G ∧ A + B - G < G) ∧
    (D * G ≤ 2 * q * gamma) := by
  intro d gamma
  have hG_pos : 0 < G := by omega
  have hG_le : G ≤ 2 * q := by omega
  have hd_ge_gamma : gamma ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have hgamma_pos : 0 < gamma := by omega
  refine ⟨⟨by omega, by omega⟩, hgap, ⟨by omega, ?_⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
  · have h1 : 4 * G * gamma ≤ 4 * (2 * q) * d :=
      Int.mul_le_mul (by omega : 4 * G ≤ 4 * (2 * q)) hd_ge_gamma (by omega) (by omega)
    have h2 : 0 ≤ d * q := Int.mul_nonneg (by omega) (by omega)
    grind
  · have h1 := Int.mul_le_mul hgap hG_le (by omega) (by omega)
    grind

/-! ## Theorems 13–15: CHSH Fraction & Eigenvalue Bounds, Hadamard Geometry & Entropy Margin -/

/-- Exact CHSH Jordan-block probability & minimum-eigenvalue bounds (cleared denominator q > 0):
    (1) If s > 0 satisfies s^2 = 8 q^2 (i.e. s/q = 2√2) and D > 0, then
        2 s - 4 q - D < 2 q, i.e., 2√2 - 2 - δ/2 < 1, so p_δ = (δ/2)/(2√2 - 2 - δ/2) > δ/2.
    (2) If r ≥ 0 satisfies r^2 = 2 L q (i.e. r/q = √(2 λ)) and D ≤ 8 r (i.e. δ/2 ≤ 4√(2 λ)),
        then D^2 ≤ 128 L q, i.e., λ ≥ δ^2 / 128. -/
theorem chsh_jordan_and_eigenvalue_bounds (q D s r L : Int)
    (hq : 0 < q) (hD : 0 < D) (hs_pos : 0 < s) (hs_sq : s * s = 8 * (q * q))
    (hr_sq : r * r = 2 * L * q) (hchsh : D ≤ 8 * r) :
    (2 * s - 4 * q - D < 2 * q) ∧ (D * D ≤ 128 * L * q) := by
  constructor
  · -- Prove s < 3 q (from s^2 = 8 q^2 < 9 q^2), hence 2 s - 4 q - D < 6 q - 4 q = 2 q
    have hlt_sq : s * s < (3 * q) * (3 * q) := by
      have hq2 : 0 < q * q := Int.mul_pos hq hq
      grind
    have hs_lt : s < 3 * q := by
      by_cases h : s < 3 * q
      · exact h
      · have hge : 3 * q ≤ s := by omega
        have : (3 * q) * (3 * q) ≤ s * s := Int.mul_le_mul hge hge (by omega) (by omega)
        omega
    omega
  · -- Square D ≤ 8 r (both ≥ 0): D^2 ≤ 64 r^2 = 128 L q
    have hsq := Int.mul_le_mul hchsh hchsh (by omega) (by omega)
    grind

/-- Exact Hadamard three-circles geometry & exponent verification (zero floating point):
    (1) √5 + 1/2 < 3  (since 5 < (5/2)^2 = 25/4, i.e., 20 < 25).
    (2) ln(2)/ln(12) > 27/100  (since 12^27 < 2^100).
    (3) With π < 22/7 and θ > 27/100, (3 θ)/(20 π) > 1/80
        (since 3 * 27 * 7 * 80 > 20 * 22 * 100). -/
theorem hadamard_geometry_and_exponent :
    20 < 25 ∧
    (12 : Nat) ^ 27 < (2 : Nat) ^ 100 ∧
    20 * 22 * 100 < 3 * 27 * 7 * 80 := by
  refine ⟨by decide, ?_, by decide⟩
  decide

/-- Exact integer certification that ln 2 - h(9/10) > 1/3 (given e < 272/100):
      2^30 * 9^27 * 100^10 > 272^10 * 10^30,
    which is equivalent to 2 * (9/10)^(9/10) * (1/10)^(1/10) > (272/100)^(1/3) > e^(1/3). -/
theorem binary_entropy_margin_gt_one_third :
    (272 : Nat) ^ 10 * (10 : Nat) ^ 30 < (2 : Nat) ^ 30 * (9 : Nat) ^ 27 * (100 : Nat) ^ 10 := by
  decide

end ExplicitCHSH

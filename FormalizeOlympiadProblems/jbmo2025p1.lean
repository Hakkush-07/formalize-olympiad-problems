import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Real

lemma ago {a b : ℝ} (pa : a > 0) (pb : b > 0) : a + b ≥ 2 * a.sqrt * b.sqrt := by
  calc
    a + b = (a.sqrt) ^ 2 + (b.sqrt) ^ 2 := by
      rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
    _ ≥ 2 * a.sqrt * b.sqrt := by
      exact two_mul_le_add_sq a.sqrt b.sqrt

lemma yd (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  linarith [two_mul_le_add_sq a b, two_mul_le_add_sq b c, two_mul_le_add_sq c a]

lemma aux (a b c : ℝ) : 2 * (a + b + c) ^ 2 / 3
  ≤ (a ^ 2 + b ^ 2 + c ^ 2 + a * b + b * c + a * c) := by
  linarith [yd a b c]

lemma cauchy3 {a b c d e f : ℝ} (pa : a > 0) (pb : b > 0) (pc : c > 0)
  (pd : d > 0) (pe : e > 0) (pf : f > 0) :
  (a + b + c) * (d + e + f) ≥ ((a * d).sqrt + (b * e).sqrt + (c * f).sqrt) ^ 2 := by
  ring_nf
  calc
    a * d + a * e + a * f + b * d + b * e + b * f + c * d + c * e + c * f
    = ((a * e) + (b * d)) + ((a * f) + (c * d)) + ((b * f) + (c * e)) + (a * d + b * e + c * f)
    := by ring
    _ ≥ 2 * (a * e).sqrt * (b * d).sqrt + 2 * (a * f).sqrt * (c * d).sqrt +
      2 * (b * f).sqrt * (c * e).sqrt + (a * d + b * e + c * f) := by
      gcongr <;> apply ago <;> apply mul_pos <;> linarith
  rw [sq_sqrt, sq_sqrt, sq_sqrt]
  rw [sqrt_mul, sqrt_mul, sqrt_mul, sqrt_mul, sqrt_mul, sqrt_mul, sqrt_mul, sqrt_mul, sqrt_mul]
  <;> linarith
  repeat
    apply mul_nonneg <;> linarith

lemma cauchy3x {a b c : ℝ} (pa : a > 0) (pb : b > 0) (pc : c > 0) :
  (a + b + c) * (1 / a + 1 / b + 1 / c) ≥ 9 := by
  calc
    (a + b + c) * (1 / a + 1 / b + 1 / c)
      ≥ ((a * (1 / a)).sqrt + (b * (1 / b)).sqrt + (c * (1 / c)).sqrt) ^ 2 := by
      apply cauchy3
      · linarith
      · linarith
      · linarith
      · exact one_div_pos.mpr pa
      · exact one_div_pos.mpr pb
      · exact one_div_pos.mpr pc
    _ = 9 := by
      field_simp
      ring_nf

lemma faydali3 {a b c d e f : ℝ} (pa : a > 0) (pb : b > 0) (pc : c > 0)
  (pd : d > 0) (pe : e > 0) (pf : f > 0) : a ^ 2 / d + b ^ 2 / e + c ^ 2 / f
  ≥ (a + b + c) ^ 2 / (d + e + f) := by
  have h: (a ^ 2 / d + b ^ 2 / e + c ^ 2 / f) * (d + e + f) ≥ (a + b + c) ^ 2 := by
    calc
      (a ^ 2 / d + b ^ 2 / e + c ^ 2 / f) * (d + e + f)
        ≥ (((a ^ 2 / d) * d).sqrt + ((b ^ 2 / e) * e).sqrt + ((c ^ 2 / f) * f).sqrt) ^ 2 := by
        apply cauchy3
        repeat
          apply mul_pos
          apply sq_pos_of_pos
          linarith
          rw [inv_pos]
          linarith
        linarith
        linarith
        linarith
      _ = ((a ^ 2).sqrt + (b ^ 2).sqrt + (c ^ 2).sqrt) ^ 2 := by
        field_simp
      _ = (a + b + c) ^ 2 := by
        rw [sqrt_sq, sqrt_sq, sqrt_sq] <;> linarith
  calc
    a ^ 2 / d + b ^ 2 / e + c ^ 2 / f
      = (a ^ 2 / d + b ^ 2 / e + c ^ 2 / f) * (d + e + f) / (d + e + f) := by
      field_simp
    _ ≥ (a + b + c) ^ 2 / (d + e + f) := by
      gcongr

lemma sqrt_le (a b : ℝ) (pa : a > 0) (_pb : b > 0) (h : a.sqrt ≤ b.sqrt) : a ≤ b := by
  exact (sqrt_le_sqrt_iff' pa).mp h

lemma div_sqrt2 (a b : ℝ) (pa : a > 0) (_pb : b > 0) : (a / b).sqrt = a.sqrt / b.sqrt := by
  refine sqrt_div ?_ b
  positivity

lemma pow4_sqrt (a : ℝ) : (a ^ 4).sqrt = a ^ 2 := by
  calc
    (a ^ 4).sqrt = ((a ^ 2) ^ 2).sqrt := by
      field_simp
    _ = a ^ 2 := by
      rw [sqrt_sq_eq_abs]
      exact abs_sq a

/-
Junior Balkan Mathematical Olympiad 2025 P1
https://artofproblemsolving.com/community/c6h3598617p35193254

Show that for all positive real numbers a, b, c

∑cyc ((a^2 + bc)^2)(b + c) ≥ (2abc(a + b + c)^2)/(ab + bc + ca)

-/
theorem jbmo2025_p1 (a b c : ℝ) (pa : a > 0) (pb : b > 0) (pc : c > 0) :
    ((a ^ 2 + b * c) ^ 2) / (b + c)
  + ((b ^ 2 + a * c) ^ 2) / (a + c)
  + ((c ^ 2 + a * b) ^ 2) / (a + b)
  ≥ (2 * a * b * c * (a + b + c) ^ 2) / (a * b + b * c + c * a) := by
  have h : (
      (a ^ 2 + b * c) ^ 2 / (b + c)
    + (b ^ 2 + a * c) ^ 2 / (a + c)
    + (c ^ 2 + a * b) ^ 2 / (a + b)
    ) * ((b + c) + (a + c) + (a + b))
    ≥ ((a ^ 2 + b * c) + (b ^ 2 + a * c) + (c ^ 2 + a * b)) ^ 2 := by
    calc
      (
        (a ^ 2 + b * c) ^ 2 / (b + c)
      + (b ^ 2 + a * c) ^ 2 / (a + c)
      + (c ^ 2 + a * b) ^ 2 / (a + b)
      ) * ((b + c) + (a + c) + (a + b))
      ≥ ((a ^ 2 + b * c) + (b ^ 2 + a * c) + (c ^ 2 + a * b)) ^ 2
      / ((b + c) + (a + c) + (a + b)) * ((b + c) + (a + c) + (a + b)) := by
        gcongr
        apply faydali3
        repeat
          positivity
      _ = ((a ^ 2 + b * c) + (b ^ 2 + a * c) + (c ^ 2 + a * b)) ^ 2 := by
        field_simp
  calc
    (
       (a ^ 2 + b * c) ^ 2) / (b + c)
    + ((b ^ 2 + a * c) ^ 2) / (a + c)
    + ((c ^ 2 + a * b) ^ 2) / (a + b)
    = (
      ((a ^ 2 + b * c) ^ 2) / (b + c)
    + ((b ^ 2 + a * c) ^ 2) / (a + c)
    + ((c ^ 2 + a * b) ^ 2) / (a + b)
    ) * ((b + c) + (a + c) + (a + b)) / ((b + c) + (a + c) + (a + b)) := by
      field_simp
    _ ≥ (((a ^ 2 + b * c) + (b ^ 2 + a * c) + (c ^ 2 + a * b)) ^ 2)
      / ((b + c) + (a + c) + (a + b)) := by
      gcongr
    _ = (a ^ 2 + b ^ 2 + c ^ 2 + a * b + b * c + c * a) ^ 2 / (2 * a + 2 * b + 2 * c) := by
      field_simp
      ring
    _ ≥ ((4 / 9) * (a + b + c) ^ 4) / (2 * a + 2 * b + 2 * c) := by
      gcongr
      apply sqrt_le
      · positivity
      · positivity
      field_simp
      rw [div_sqrt2]
      rw [sqrt_sq]
      norm_num
      rw [pow4_sqrt]
      · apply aux
      · positivity
      · positivity
      positivity
    _ = (2 / 9) * (a + b + c) ^ 3 := by
      field_simp
      norm_num
    _ = ((2 / 9) * (a + b + c) ^ 2) * ((a + b + c)
      * (1 / a + 1 / b + 1 / c)
      / (1 / a + 1 / b + 1 / c)) := by
      field_simp
    _ ≥ ((2 / 9) * (a + b + c) ^ 2) * (9 / (1 / a + 1 / b + 1 / c)) := by
      gcongr
      exact cauchy3x pa pb pc
    _ = (2 * a * b * c * (a + b + c) ^ 2) / (a * b + b * c + c * a) := by
      field_simp
      ring

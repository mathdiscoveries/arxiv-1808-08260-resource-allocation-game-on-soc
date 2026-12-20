/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ResourceAllocGame.Defs
public import ResourceAllocGame.UniformMeasure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Utility Properties, Unique Pessimistic Best Responses, and Claim C0

Proves:
- Non-negativity, strict monotonicity, concavity, strict concavity on `[0, 1]`, and `C¹`
  differentiability of `util`.
- Lemma 1 (reduction to realized vectors) and Lemma 2 (closed-form unique maximizer for
  middle players, plus leaf players), establishing `IsBestResponse B i f ↔ clampPlayer i f = pessimisticMove i f`.
- Exact uniformity of `pickFromNonempty` on `Fin 60` for every nonempty subset `S ⊆ Fin 5`.
- Claim C0 (`game_wellPosed_and_bestResponse_char`).
-/

@[expose] public section

open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set Filter

namespace ResourceAllocGame

/-! ### Part 1: Properties of `util` -/

lemma util_zero : util 0 = 0 := by
  unfold util; norm_num

lemma util_of_le_one {x : ℝ} (hx : x ≤ 1) : util x = 2 * x - x ^ 2 / 2 := by
  unfold util; rw [ite_eq_left hx]

lemma util_of_gt_one {x : ℝ} (hx : 1 < x) : util x = x + 1 / 2 := by
  unfold util; rw [ite_eq_right (not_le.mpr hx)]

lemma util_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ util x := by
  by_cases h1 : x ≤ 1
  · rw [util_of_le_one h1]; nlinarith
  · push Not at h1; rw [util_of_gt_one h1]; linarith

lemma util_le_linear (x : ℝ) : util x ≤ x + 1 / 2 := by
  by_cases h1 : x ≤ 1
  · rw [util_of_le_one h1]; nlinarith [sq_nonneg (x - 1)]
  · push Not at h1; rw [util_of_gt_one h1]

lemma util_strictMonoOn : StrictMonoOn util (Ici 0) := by
  intro x hx y hy hxy
  dsimp [Ici] at hx hy
  by_cases hx1 : x ≤ 1
  · by_cases hy1 : y ≤ 1
    · rw [util_of_le_one hx1, util_of_le_one hy1]; nlinarith
    · push Not at hy1
      rw [util_of_le_one hx1, util_of_gt_one hy1]
      nlinarith [sq_nonneg (x - 1)]
  · push Not at hx1
    have hy1 : 1 < y := hx1.trans hxy
    rw [util_of_gt_one hx1, util_of_gt_one hy1]; linarith

lemma util_monoOn {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : util x ≤ util y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (util_strictMonoOn hx (hx.trans hxy) hlt).le

lemma util_concaveOn : ConcaveOn ℝ (Ici 0) util := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  by_cases hxy1 : a * x + b * y ≤ 1
  · rw [util_of_le_one hxy1]
    by_cases hx1 : x ≤ 1
    · by_cases hy1 : y ≤ 1
      · rw [util_of_le_one hx1, util_of_le_one hy1]
        have hdiff :
            (2 * (a * x + b * y) - (a * x + b * y) ^ 2 / 2) -
              (a * (2 * x - x ^ 2 / 2) + b * (2 * y - y ^ 2 / 2)) =
              a * b / 2 * (x - y) ^ 2 := by
          have hb_eq : b = 1 - a := by linarith
          subst hb_eq; ring
        have hnn : 0 ≤ a * b / 2 * (x - y) ^ 2 := by positivity
        linarith
      · push Not at hy1
        rw [util_of_le_one hx1, util_of_gt_one hy1]
        have hb_eq : b = 1 - a := by linarith
        have ha1 : a ≤ 1 := by linarith
        have hgap : y - 1 ≤ a * (y - x) := by nlinarith
        have hsq : (y - 1) ^ 2 ≤ a * (x - y) ^ 2 := by
          have h1 : (y - 1) ^ 2 ≤ (a * (y - x)) ^ 2 := by nlinarith
          have h2 : (a * (y - x)) ^ 2 = a ^ 2 * (x - y) ^ 2 := by ring
          have h3 : a ^ 2 ≤ a := by nlinarith
          nlinarith [sq_nonneg (x - y)]
        have hdiff :
            (2 * (a * x + b * y) - (a * x + b * y) ^ 2 / 2) -
              (a * (2 * x - x ^ 2 / 2) + b * (y + 1 / 2)) =
              b / 2 * (a * (x - y) ^ 2 - (y - 1) ^ 2) := by
          subst hb_eq; ring
        have hnn : 0 ≤ b / 2 * (a * (x - y) ^ 2 - (y - 1) ^ 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
    · push Not at hx1
      by_cases hy1 : y ≤ 1
      · rw [util_of_gt_one hx1, util_of_le_one hy1]
        have ha_eq : a = 1 - b := by linarith
        have hb1 : b ≤ 1 := by linarith
        have hgap : x - 1 ≤ b * (x - y) := by nlinarith
        have hsq : (x - 1) ^ 2 ≤ b * (x - y) ^ 2 := by
          have h1 : (x - 1) ^ 2 ≤ (b * (x - y)) ^ 2 := by nlinarith
          have h2 : (b * (x - y)) ^ 2 = b ^ 2 * (x - y) ^ 2 := by ring
          have h3 : b ^ 2 ≤ b := by nlinarith
          nlinarith [sq_nonneg (x - y)]
        have hdiff :
            (2 * (a * x + b * y) - (a * x + b * y) ^ 2 / 2) -
              (a * (x + 1 / 2) + b * (2 * y - y ^ 2 / 2)) =
              a / 2 * (b * (x - y) ^ 2 - (x - 1) ^ 2) := by
          subst ha_eq; ring
        have hnn : 0 ≤ a / 2 * (b * (x - y) ^ 2 - (x - 1) ^ 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      · push Not at hy1
        exfalso
        have hpos : 0 < a * (x - 1) + b * (y - 1) := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · have h1 : 0 < a * (x - 1) := mul_pos ha' (by linarith)
            have h2 : 0 ≤ b * (y - 1) := mul_nonneg hb (by linarith)
            linarith
        linarith
  · push Not at hxy1
    rw [util_of_gt_one hxy1]
    have h1 := mul_le_mul_of_nonneg_left (util_le_linear x) ha
    have h2 := mul_le_mul_of_nonneg_left (util_le_linear y) hb
    linarith

lemma util_strictConcaveOn : StrictConcaveOn ℝ (Icc 0 1) util := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hne a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hxy1 : a * x + b * y ≤ 1 := by nlinarith [hx.2, hy.2]
  rw [util_of_le_one hx.2, util_of_le_one hy.2, util_of_le_one hxy1]
  have hdiff :
      (2 * (a * x + b * y) - (a * x + b * y) ^ 2 / 2) -
        (a * (2 * x - x ^ 2 / 2) + b * (2 * y - y ^ 2 / 2)) =
        a * b / 2 * (x - y) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; ring
  have hpos : 0 < a * b / 2 * (x - y) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

lemma util_hasDerivAt (x : ℝ) : HasDerivAt util (if x ≤ 1 then 2 - x else 1) x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    have heq : util =ᶠ[𝓝 x] (fun t : ℝ => 2 * t - t ^ 2 / 2) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact util_of_le_one ht.le
    have hd : HasDerivAt (fun t : ℝ => 2 * t - t ^ 2 / 2) (2 - x) x := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) (2 * 1) x := (hasDerivAt_id x).const_mul 2
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      convert h1.sub h2 using 1; ring
    exact hd.congr_of_eventuallyEq heq
  · rw [ite_eq_left le_rfl, show (2 : ℝ) - 1 = 1 by norm_num]
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε, hε, fun t hne ht => ?_⟩
    simp only [smul_eq_mul, Real.dist_eq, sub_zero, Set.mem_compl_iff, Set.mem_singleton_iff] at ht hne ⊢
    rw [util_of_le_one le_rfl]
    by_cases ht0 : t ≤ 0
    · rw [util_of_le_one (by linarith)]
      have hcalc : t⁻¹ * (2 * (1 + t) - (1 + t) ^ 2 / 2 - (2 * 1 - 1 ^ 2 / 2)) - 1 = -(t / 2) := by
        have ht_ne : t ≠ 0 := hne
        field_simp [ht_ne]; ring
      rw [hcalc, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · push Not at ht0
      rw [util_of_gt_one (by linarith)]
      have hcalc : t⁻¹ * (1 + t + 1 / 2 - (2 * 1 - 1 ^ 2 / 2)) - 1 = 0 := by
        have ht_ne : t ≠ 0 := hne
        field_simp [ht_ne]; ring
      rw [hcalc, abs_zero]
      exact hε
  · rw [ite_eq_right (not_le.mpr hgt)]
    have heq : util =ᶠ[𝓝 x] (fun t : ℝ => t + 1 / 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact util_of_gt_one ht
    have hd : HasDerivAt (fun t : ℝ => t + 1 / 2) 1 x :=
      (hasDerivAt_id x).add_const (1 / 2 : ℝ)
    exact hd.congr_of_eventuallyEq heq

/-! ### Part 2: Lemma 2 — Unique Closed-Form Maximizer for a Middle Player -/

/-- Exact feasibility and strict uniqueness of Lemma 2's closed-form optimizer for any
middle player with weights `w₁ + w₂ = 1`, `w₁, w₂ ∈ (1/3, 2/3)`, and caps `c₁, c₂ ≥ 0`. -/
lemma middle_opt_unique {w₁ w₂ c₁ c₂ : ℝ} (hw1 : 1 / 3 < w₁) (hw2 : 1 / 3 < w₂)
    (hwsum : w₁ + w₂ = 1) (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) :
    (0 ≤ min c₁ (max (3 * w₁ - 1) (1 - c₂)) ∧
      min c₁ (max (3 * w₁ - 1) (1 - c₂)) ≤ c₁ ∧
      0 ≤ min c₂ (max (3 * w₂ - 1) (1 - c₁)) ∧
      min c₂ (max (3 * w₂ - 1) (1 - c₁)) ≤ c₂ ∧
      min c₁ (max (3 * w₁ - 1) (1 - c₂)) + min c₂ (max (3 * w₂ - 1) (1 - c₁)) ≤ 1) ∧
    (∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ c₁ → 0 ≤ y₂ → y₂ ≤ c₂ → y₁ + y₂ ≤ 1 →
      w₁ * util y₁ + w₂ * util y₂ ≤
        w₁ * util (min c₁ (max (3 * w₁ - 1) (1 - c₂))) +
        w₂ * util (min c₂ (max (3 * w₂ - 1) (1 - c₁)))) ∧
    (∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ c₁ → 0 ≤ y₂ → y₂ ≤ c₂ → y₁ + y₂ ≤ 1 →
      w₁ * util (min c₁ (max (3 * w₁ - 1) (1 - c₂))) +
        w₂ * util (min c₂ (max (3 * w₂ - 1) (1 - c₁))) ≤
        w₁ * util y₁ + w₂ * util y₂ →
      y₁ = min c₁ (max (3 * w₁ - 1) (1 - c₂)) ∧
      y₂ = min c₂ (max (3 * w₂ - 1) (1 - c₁))) := by
  set a₁ : ℝ := 3 * w₁ - 1
  set a₂ : ℝ := 3 * w₂ - 1
  set x₁ : ℝ := min c₁ (max a₁ (1 - c₂))
  set x₂ : ℝ := min c₂ (max a₂ (1 - c₁))
  have ha1_pos : 0 < a₁ := by dsimp [a₁]; linarith
  have ha2_pos : 0 < a₂ := by dsimp [a₂]; linarith
  have hasum : a₁ + a₂ = 1 := by dsimp [a₁, a₂]; linarith
  have hw1_pos : 0 < w₁ := by linarith
  have hw2_pos : 0 < w₂ := by linarith
  -- Algebraic helper: for `u, v ∈ [0, 1]` on the simplex boundary, `h(u) - h(v) = ((v - a₁)² - (u - a₁)²) / 2`
  have hh_diff : ∀ s t : ℝ,
      (w₁ * (2 * s - s ^ 2 / 2) + w₂ * (2 * (1 - s) - (1 - s) ^ 2 / 2)) -
      (w₁ * (2 * t - t ^ 2 / 2) + w₂ * (2 * (1 - t) - (1 - t) ^ 2 / 2)) =
      ((t - a₁) ^ 2 - (s - a₁) ^ 2) / 2 := by
    intro s t
    have hw2_eq : w₂ = 1 - w₁ := by linarith
    dsimp [a₁]; rw [hw2_eq]; ring
  -- Helper: comparing `(x, y)` to `(x, 1 - x)` or `(1 - y, y)` on `simplex2`
  have hpush_y : ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → 0 ≤ y₂ → y₁ + y₂ ≤ 1 →
      w₁ * util y₁ + w₂ * util y₂ ≤
        w₁ * (2 * y₁ - y₁ ^ 2 / 2) + w₂ * (2 * (1 - y₁) - (1 - y₁) ^ 2 / 2) := by
    intro y₁ y₂ hy1 hy2 hy12
    rw [util_of_le_one (by linarith), util_of_le_one (by linarith)]
    have hdiff : (2 * (1 - y₁) - (1 - y₁) ^ 2 / 2) - (2 * y₂ - y₂ ^ 2 / 2) =
        (1 - y₁ - y₂) * (3 + y₁ - y₂) / 2 := by ring
    have hnn : 0 ≤ (1 - y₁ - y₂) * (3 + y₁ - y₂) / 2 := by nlinarith
    nlinarith
  have hpush_x : ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → 0 ≤ y₂ → y₁ + y₂ ≤ 1 →
      w₁ * util y₁ + w₂ * util y₂ ≤
        w₁ * (2 * (1 - y₂) - (1 - y₂) ^ 2 / 2) + w₂ * (2 * y₂ - y₂ ^ 2 / 2) := by
    intro y₁ y₂ hy1 hy2 hy12
    rw [util_of_le_one (by linarith), util_of_le_one (by linarith)]
    have hdiff : (2 * (1 - y₂) - (1 - y₂) ^ 2 / 2) - (2 * y₁ - y₁ ^ 2 / 2) =
        (1 - y₁ - y₂) * (3 + y₂ - y₁) / 2 := by ring
    have hnn : 0 ≤ (1 - y₁ - y₂) * (3 + y₂ - y₁) / 2 := by nlinarith
    nlinarith
  -- Case split on `c₁ ≥ a₁ ∧ c₂ ≥ a₂`, `c₂ < a₂`, or `c₁ < a₁`
  by_cases h1 : a₁ ≤ c₁ ∧ a₂ ≤ c₂
  · have hx1_eq : x₁ = a₁ := by
      dsimp [x₁]; rw [max_eq_left (by linarith [h1.2]), min_eq_right h1.1]
    have hx2_eq : x₂ = a₂ := by
      dsimp [x₂]; rw [max_eq_left (by linarith [h1.1]), min_eq_right h1.2]
    have ha1_le1 : a₁ ≤ 1 := by linarith
    have ha2_le1 : a₂ ≤ 1 := by linarith
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_⟩
    · intro y₁ y₂ hy1 hy1c hy2 hy2c hy12
      rw [hx1_eq, hx2_eq, util_of_le_one ha1_le1, util_of_le_one ha2_le1]
      have hp := hpush_y y₁ y₂ hy1 hy2 hy12
      have hd := hh_diff a₁ y₁
      rw [show (1 : ℝ) - a₁ = a₂ by linarith, sub_self, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hd
      have hsq : 0 ≤ (y₁ - a₁) ^ 2 / 2 := by positivity
      linarith
    · intro y₁ y₂ hy1 hy1c hy2 hy2c hy12 hge
      rw [hx1_eq, hx2_eq] at hge ⊢
      have hp := hpush_y y₁ y₂ hy1 hy2 hy12
      have hd := hh_diff a₁ y₁
      rw [show (1 : ℝ) - a₁ = a₂ by linarith, sub_self, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hd
      have hu_a : w₁ * util a₁ + w₂ * util a₂ =
          w₁ * (2 * a₁ - a₁ ^ 2 / 2) + w₂ * (2 * a₂ - a₂ ^ 2 / 2) := by
        rw [util_of_le_one ha1_le1, util_of_le_one ha2_le1]
      have hsq0 : (y₁ - a₁) ^ 2 ≤ 0 := by linarith
      have hy1_eq : y₁ = a₁ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
      subst hy1_eq
      rw [util_of_le_one ha1_le1, util_of_le_one ha2_le1,
        util_of_le_one (show y₂ ≤ 1 by linarith)] at hge
      have hdiff : (2 * a₂ - a₂ ^ 2 / 2) - (2 * y₂ - y₂ ^ 2 / 2) =
          (a₂ - y₂) * (4 - a₂ - y₂) / 2 := by ring
      have hle0 : w₂ * ((a₂ - y₂) * (4 - a₂ - y₂) / 2) ≤ 0 := by linarith
      have h4 : 0 < 4 - a₂ - y₂ := by linarith
      have hy2_le : y₂ ≤ a₂ := by linarith
      have hy2_eq : y₂ = a₂ := by
        by_contra hne
        have hpos : 0 < w₂ * ((a₂ - y₂) * (4 - a₂ - y₂) / 2) :=
          mul_pos hw2_pos (div_pos (mul_pos (sub_pos.mpr (lt_of_le_of_ne hy2_le hne)) h4) (by norm_num : (0 : ℝ) < 2))
        linarith
      exact ⟨rfl, hy2_eq⟩
  · by_cases hc2_lt : c₂ < a₂
    · have hx2_eq : x₂ = c₂ := by
        dsimp [x₂]; exact min_eq_left (le_max_of_le_left hc2_lt.le)
      have hx1_eq : x₁ = min c₁ (1 - c₂) := by
        dsimp [x₁]; rw [max_eq_right (by linarith)]
      by_cases hsum : c₁ + c₂ ≤ 1
      · have hx1_c1 : x₁ = c₁ := by rw [hx1_eq]; exact min_eq_left (by linarith)
        refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_⟩
        · intro y₁ y₂ hy1 hy1c hy2 hy2c _
          rw [hx1_c1, hx2_eq]
          have hu1 := mul_le_mul_of_nonneg_left (util_monoOn hy1 hy1c) hw1_pos.le
          have hu2 := mul_le_mul_of_nonneg_left (util_monoOn hy2 hy2c) hw2_pos.le
          linarith
        · intro y₁ y₂ hy1 hy1c hy2 hy2c _ hge
          rw [hx1_c1, hx2_eq] at hge ⊢
          have hu1 := mul_le_mul_of_nonneg_left (util_monoOn hy1 hy1c) hw1_pos.le
          have hu2 := mul_le_mul_of_nonneg_left (util_monoOn hy2 hy2c) hw2_pos.le
          constructor
          · by_contra hne
            have hlt := mul_lt_mul_of_pos_left (util_strictMonoOn hy1 hc1 (lt_of_le_of_ne hy1c hne)) hw1_pos
            linarith
          · by_contra hne
            have hlt := mul_lt_mul_of_pos_left (util_strictMonoOn hy2 hc2 (lt_of_le_of_ne hy2c hne)) hw2_pos
            linarith
      · push Not at hsum
        have hx1_c2 : x₁ = 1 - c₂ := by rw [hx1_eq]; exact min_eq_right (by linarith)
        have hc2_le1 : c₂ ≤ 1 := by linarith
        have h1c2_le1 : 1 - c₂ ≤ 1 := by linarith
        refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_⟩
        · intro y₁ y₂ hy1 hy1c hy2 hy2c hy12
          rw [hx1_c2, hx2_eq, util_of_le_one h1c2_le1, util_of_le_one hc2_le1]
          have hp := hpush_x y₁ y₂ hy1 hy2 hy12
          have hd := hh_diff (1 - c₂) (1 - y₂)
          rw [show (1 : ℝ) - (1 - c₂) = c₂ by ring, show (1 : ℝ) - (1 - y₂) = y₂ by ring] at hd
          have hfact : ((1 - y₂ - a₁) ^ 2 - (1 - c₂ - a₁) ^ 2) / 2 =
              (c₂ - y₂) * (2 * a₂ - c₂ - y₂) / 2 := by
            have : a₁ = 1 - a₂ := by linarith
            rw [this]; ring
          have hnn : 0 ≤ (c₂ - y₂) * (2 * a₂ - c₂ - y₂) / 2 :=
            div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
          linarith
        · intro y₁ y₂ hy1 hy1c hy2 hy2c hy12 hge
          rw [hx1_c2, hx2_eq] at hge ⊢
          have hu_c : w₁ * util (1 - c₂) + w₂ * util c₂ =
              w₁ * (2 * (1 - c₂) - (1 - c₂) ^ 2 / 2) + w₂ * (2 * c₂ - c₂ ^ 2 / 2) := by
            rw [util_of_le_one h1c2_le1, util_of_le_one hc2_le1]
          have hp := hpush_x y₁ y₂ hy1 hy2 hy12
          have hd := hh_diff (1 - c₂) (1 - y₂)
          rw [show (1 : ℝ) - (1 - c₂) = c₂ by ring, show (1 : ℝ) - (1 - y₂) = y₂ by ring] at hd
          have hfact : ((1 - y₂ - a₁) ^ 2 - (1 - c₂ - a₁) ^ 2) / 2 =
              (c₂ - y₂) * (2 * a₂ - c₂ - y₂) / 2 := by
            have : a₁ = 1 - a₂ := by linarith
            rw [this]; ring
          have hle0 : (c₂ - y₂) * (2 * a₂ - c₂ - y₂) / 2 ≤ 0 := by linarith
          have hpos2 : 0 < 2 * a₂ - c₂ - y₂ := by linarith
          have hy2_eq : y₂ = c₂ := by
            by_contra hne
            have hpos := div_pos (mul_pos (sub_pos.mpr (lt_of_le_of_ne hy2c hne)) hpos2) (by norm_num : (0 : ℝ) < 2)
            linarith
          subst hy2_eq
          rw [util_of_le_one h1c2_le1, util_of_le_one hc2_le1,
            util_of_le_one (show y₁ ≤ 1 by linarith)] at hge
          have hdiff : (2 * (1 - y₂) - (1 - y₂) ^ 2 / 2) - (2 * y₁ - y₁ ^ 2 / 2) =
              (1 - y₂ - y₁) * (3 + y₂ - y₁) / 2 := by ring
          have hle1 : w₁ * ((1 - y₂ - y₁) * (3 + y₂ - y₁) / 2) ≤ 0 := by linarith
          have hpos3 : 0 < 3 + y₂ - y₁ := by linarith
          have hy1_le : y₁ ≤ 1 - y₂ := by linarith
          have hy1_eq : y₁ = 1 - y₂ := by
            by_contra hne
            have hpos := mul_pos hw1_pos
              (div_pos (mul_pos (sub_pos.mpr (lt_of_le_of_ne hy1_le hne)) hpos3) (by norm_num : (0 : ℝ) < 2))
            linarith
          exact ⟨hy1_eq, rfl⟩
    · -- Symmetric Case 3: `c₁ < a₁` (and `a₂ ≤ c₂`)
      push Not at hc2_lt
      have hc1_lt : c₁ < a₁ := by
        by_contra hge; push Not at hge; exact h1 ⟨hge, hc2_lt⟩
      have hx1_eq : x₁ = c₁ := by
        dsimp [x₁]; exact min_eq_left (le_max_of_le_left hc1_lt.le)
      have hx2_eq : x₂ = min c₂ (1 - c₁) := by
        dsimp [x₂]; rw [max_eq_right (by linarith)]
      by_cases hsum : c₁ + c₂ ≤ 1
      · have hx2_c2 : x₂ = c₂ := by rw [hx2_eq]; exact min_eq_left (by linarith)
        refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_⟩
        · intro y₁ y₂ hy1 hy1c hy2 hy2c _
          rw [hx1_eq, hx2_c2]
          have hu1 := mul_le_mul_of_nonneg_left (util_monoOn hy1 hy1c) hw1_pos.le
          have hu2 := mul_le_mul_of_nonneg_left (util_monoOn hy2 hy2c) hw2_pos.le
          linarith
        · intro y₁ y₂ hy1 hy1c hy2 hy2c _ hge
          rw [hx1_eq, hx2_c2] at hge ⊢
          have hu1 := mul_le_mul_of_nonneg_left (util_monoOn hy1 hy1c) hw1_pos.le
          have hu2 := mul_le_mul_of_nonneg_left (util_monoOn hy2 hy2c) hw2_pos.le
          constructor
          · by_contra hne
            have hlt := mul_lt_mul_of_pos_left (util_strictMonoOn hy1 hc1 (lt_of_le_of_ne hy1c hne)) hw1_pos
            linarith
          · by_contra hne
            have hlt := mul_lt_mul_of_pos_left (util_strictMonoOn hy2 hc2 (lt_of_le_of_ne hy2c hne)) hw2_pos
            linarith
      · push Not at hsum
        have hx2_c1 : x₂ = 1 - c₁ := by rw [hx2_eq]; exact min_eq_right (by linarith)
        have hc1_le1 : c₁ ≤ 1 := by linarith
        have h1c1_le1 : 1 - c₁ ≤ 1 := by linarith
        refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_⟩
        · intro y₁ y₂ hy1 hy1c hy2 hy2c hy12
          rw [hx1_eq, hx2_c1, util_of_le_one hc1_le1, util_of_le_one h1c1_le1]
          have hp := hpush_y y₁ y₂ hy1 hy2 hy12
          have hd := hh_diff c₁ y₁
          have hfact : ((y₁ - a₁) ^ 2 - (c₁ - a₁) ^ 2) / 2 =
              (c₁ - y₁) * (2 * a₁ - c₁ - y₁) / 2 := by ring
          have hnn : 0 ≤ (c₁ - y₁) * (2 * a₁ - c₁ - y₁) / 2 :=
            div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
          linarith
        · intro y₁ y₂ hy1 hy1c hy2 hy2c hy12 hge
          rw [hx1_eq, hx2_c1] at hge ⊢
          have hu_c : w₁ * util c₁ + w₂ * util (1 - c₁) =
              w₁ * (2 * c₁ - c₁ ^ 2 / 2) + w₂ * (2 * (1 - c₁) - (1 - c₁) ^ 2 / 2) := by
            rw [util_of_le_one hc1_le1, util_of_le_one h1c1_le1]
          have hp := hpush_y y₁ y₂ hy1 hy2 hy12
          have hd := hh_diff c₁ y₁
          have hfact : ((y₁ - a₁) ^ 2 - (c₁ - a₁) ^ 2) / 2 =
              (c₁ - y₁) * (2 * a₁ - c₁ - y₁) / 2 := by ring
          have hle0 : (c₁ - y₁) * (2 * a₁ - c₁ - y₁) / 2 ≤ 0 := by linarith
          have hpos1 : 0 < 2 * a₁ - c₁ - y₁ := by linarith
          have hy1_eq : y₁ = c₁ := by
            by_contra hne
            have hpos := div_pos (mul_pos (sub_pos.mpr (lt_of_le_of_ne hy1c hne)) hpos1) (by norm_num : (0 : ℝ) < 2)
            linarith
          subst hy1_eq
          rw [util_of_le_one hc1_le1, util_of_le_one h1c1_le1,
            util_of_le_one (show y₂ ≤ 1 by linarith)] at hge
          have hdiff : (2 * (1 - y₁) - (1 - y₁) ^ 2 / 2) - (2 * y₂ - y₂ ^ 2 / 2) =
              (1 - y₁ - y₂) * (3 + y₁ - y₂) / 2 := by ring
          have hle2 : w₂ * ((1 - y₁ - y₂) * (3 + y₁ - y₂) / 2) ≤ 0 := by linarith
          have hpos3 : 0 < 3 + y₁ - y₂ := by linarith
          have hy2_le : y₂ ≤ 1 - y₁ := by linarith
          have hy2_eq : y₂ = 1 - y₁ := by
            by_contra hne
            have hpos := mul_pos hw2_pos
              (div_pos (mul_pos (sub_pos.mpr (lt_of_le_of_ne hy2_le hne)) hpos3) (by norm_num : (0 : ℝ) < 2))
            linarith
          exact ⟨rfl, hy2_eq⟩

/-! ### Part 3: Lemma 1 (Reduction to Clamped Realized Vectors) and `pessimisticMove` Optimality -/

lemma clampPlayer_mem_feasible {B : ℝ} {f : Profile} (hf : f ∈ feasibleSet B) (i : Fin 5) :
    clampPlayer i f ∈ feasibleSet B := by
  rcases hf with ⟨⟨h1l, h1u⟩, ⟨h21, h22, h2s⟩, ⟨h31, h32, h3s⟩, ⟨h41, h42, h4s⟩, ⟨h5l, h5u⟩⟩
  fin_cases i
  · exact ⟨⟨le_min h1l h21, (min_le_left _ _).trans h1u⟩, ⟨h21, h22, h2s⟩,
      ⟨h31, h32, h3s⟩, ⟨h41, h42, h4s⟩, ⟨h5l, h5u⟩⟩
  · exact ⟨⟨h1l, h1u⟩, ⟨le_min h21 h1l, le_min h22 h31,
      (add_le_add (min_le_left _ _) (min_le_left _ _)).trans h2s⟩,
      ⟨h31, h32, h3s⟩, ⟨h41, h42, h4s⟩, ⟨h5l, h5u⟩⟩
  · exact ⟨⟨h1l, h1u⟩, ⟨h21, h22, h2s⟩, ⟨le_min h31 h22, le_min h32 h41,
      (add_le_add (min_le_left _ _) (min_le_left _ _)).trans h3s⟩,
      ⟨h41, h42, h4s⟩, ⟨h5l, h5u⟩⟩
  · exact ⟨⟨h1l, h1u⟩, ⟨h21, h22, h2s⟩, ⟨h31, h32, h3s⟩,
      ⟨le_min h41 h32, le_min h42 h5l,
      (add_le_add (min_le_left _ _) (min_le_left _ _)).trans h4s⟩, ⟨h5l, h5u⟩⟩
  · exact ⟨⟨h1l, h1u⟩, ⟨h21, h22, h2s⟩, ⟨h31, h32, h3s⟩, ⟨h41, h42, h4s⟩,
      ⟨le_min h5l h42, (min_le_left _ _).trans h5u⟩⟩

lemma clampPlayer_sameOther (i : Fin 5) (f : Profile) :
    SameOtherPlayers i f (clampPlayer i f) := by
  fin_cases i <;> simp [SameOtherPlayers, clampPlayer]

lemma clampPlayer_capped (i : Fin 5) (f : Profile) :
    CappedByNeighbors i f (clampPlayer i f) := by
  fin_cases i <;> simp [CappedByNeighbors, clampPlayer]

lemma playerUtil_clampPlayer (i : Fin 5) (f : Profile) :
    playerUtil i (clampPlayer i f) = playerUtil i f := by
  fin_cases i <;> simp [playerUtil, realizedProfile, clampPlayer, min_comm]

/-- For every `f ∈ feasibleSet B` (`B ≥ 1`) and `i : Fin 5`, `pessimisticMove i f` is the
unique maximizer of `playerUtil i` over neighbor-capped feasible unilateral deviations. -/
lemma pessimisticMove_unique_max {B : ℝ} (hB : 1 ≤ B) {f : Profile} (hf : f ∈ feasibleSet B)
    (i : Fin 5) :
    (SameOtherPlayers i f (pessimisticMove i f) ∧
      pessimisticMove i f ∈ feasibleSet B ∧
      CappedByNeighbors i f (pessimisticMove i f) ∧
      ∀ h : Profile, SameOtherPlayers i f h → h ∈ feasibleSet B → CappedByNeighbors i f h →
        playerUtil i h ≤ playerUtil i (pessimisticMove i f)) ∧
    (∀ g : Profile,
      SameOtherPlayers i f g → g ∈ feasibleSet B → CappedByNeighbors i f g →
      (∀ h : Profile, SameOtherPlayers i f h → h ∈ feasibleSet B → CappedByNeighbors i f h →
        playerUtil i h ≤ playerUtil i g) →
      g = pessimisticMove i f) := by
  rcases hf with ⟨⟨h1l, h1u⟩, ⟨h21, h22, h2s⟩, ⟨h31, h32, h3s⟩, ⟨h41, h42, h4s⟩, ⟨h5l, h5u⟩⟩
  fin_cases i
  · -- Player 1 (leaf)
    have hfeas : pessimisticMove 0 f ∈ feasibleSet B := by
      dsimp [pessimisticMove, feasibleSet, simplex2]
      exact ⟨⟨h21, by linarith⟩, ⟨h21, h22, h2s⟩, ⟨h31, h32, h3s⟩, ⟨h41, h42, h4s⟩, ⟨h5l, h5u⟩⟩
    have hmax : ∀ h : Profile, SameOtherPlayers 0 f h → h ∈ feasibleSet B → CappedByNeighbors 0 f h →
        playerUtil 0 h ≤ playerUtil 0 (pessimisticMove 0 f) := by
      intro h hsame hhf hcap
      simp only [SameOtherPlayers] at hsame
      simp only [CappedByNeighbors] at hcap
      simp only [playerUtil, realizedProfile, pessimisticMove, hsame, min_self]
      rw [min_eq_left hcap]
      exact util_monoOn hhf.1.1 hcap
    refine ⟨⟨rfl, hfeas, le_rfl, hmax⟩, ?_⟩
    intro g hsame hgf hcap hgmax
    have hge := hgmax (pessimisticMove 0 f) rfl hfeas le_rfl
    simp only [SameOtherPlayers] at hsame
    simp only [CappedByNeighbors] at hcap
    simp only [playerUtil, realizedProfile, pessimisticMove, hsame, min_self, min_eq_left hcap] at hge
    have hg1 : g.1 = f.2.1.1 := by
      by_contra hne
      have hlt := util_strictMonoOn hgf.1.1 h21 (lt_of_le_of_ne hcap hne)
      linarith
    rcases g with ⟨g1, g2⟩; simp only at hsame hg1
    simp only [pessimisticMove, hg1, hsame]
  · -- Player 2 (middle, weights 3/5 and 2/5)
    obtain ⟨hopt_f, hopt_max, hopt_uniq⟩ :=
      middle_opt_unique (w₁ := 3 / 5) (w₂ := 2 / 5) (c₁ := f.1) (c₂ := f.2.2.1.1)
        (by norm_num) (by norm_num) (by norm_num) h1l h31
    have ha1 : (3 : ℝ) * (3 / 5) - 1 = 4 / 5 := by norm_num
    have ha2 : (3 : ℝ) * (2 / 5) - 1 = 1 / 5 := by norm_num
    simp only [ha1, ha2] at hopt_f hopt_max hopt_uniq
    have hfeas : pessimisticMove 1 f ∈ feasibleSet B :=
      ⟨⟨h1l, h1u⟩, ⟨hopt_f.1, hopt_f.2.2.1, hopt_f.2.2.2.2⟩,
        ⟨h31, h32, h3s⟩, ⟨h41, h42, h4s⟩, ⟨h5l, h5u⟩⟩
    have hcap_p : CappedByNeighbors 1 f (pessimisticMove 1 f) := ⟨hopt_f.2.1, hopt_f.2.2.2.1⟩
    have hmax : ∀ h : Profile, SameOtherPlayers 1 f h → h ∈ feasibleSet B → CappedByNeighbors 1 f h →
        playerUtil 1 h ≤ playerUtil 1 (pessimisticMove 1 f) := by
      intro h hsame hhf hcap
      rcases hsame with ⟨hs1, hs22⟩
      rcases hcap with ⟨hc1, hc2⟩
      simp only [playerUtil, realizedProfile, pessimisticMove, hs1, hs22,
        min_eq_right hc1, min_eq_left hc2, min_eq_right hopt_f.2.1, min_eq_left hopt_f.2.2.2.1]
      exact hopt_max h.2.1.1 h.2.1.2 hhf.2.1.1 hc1 hhf.2.1.2.1 hc2 hhf.2.1.2.2
    refine ⟨⟨⟨rfl, rfl⟩, hfeas, hcap_p, hmax⟩, ?_⟩
    intro g hsame hgf hcap hgmax
    have hge := hgmax (pessimisticMove 1 f) ⟨rfl, rfl⟩ hfeas hcap_p
    rcases hsame with ⟨hs1, hs22⟩
    rcases hcap with ⟨hc1, hc2⟩
    simp only [playerUtil, realizedProfile, pessimisticMove, hs1, hs22,
      min_eq_right hc1, min_eq_left hc2, min_eq_right hopt_f.2.1, min_eq_left hopt_f.2.2.2.1] at hge
    obtain ⟨hg21, hg23⟩ := hopt_uniq g.2.1.1 g.2.1.2 hgf.2.1.1 hc1 hgf.2.1.2.1 hc2 hgf.2.1.2.2 hge
    rcases g with ⟨g1, ⟨g21, g23⟩, g22⟩
    simp only at hs1 hs22 hg21 hg23
    simp only [pessimisticMove, hs1, hs22, hg21, hg23]
  · -- Player 3 (middle, weights 1/2 and 1/2)
    obtain ⟨hopt_f, hopt_max, hopt_uniq⟩ :=
      middle_opt_unique (w₁ := 1 / 2) (w₂ := 1 / 2) (c₁ := f.2.1.2) (c₂ := f.2.2.2.1.1)
        (by norm_num) (by norm_num) (by norm_num) h22 h41
    have ha1 : (3 : ℝ) * (1 / 2) - 1 = 1 / 2 := by norm_num
    simp only [ha1] at hopt_f hopt_max hopt_uniq
    have hfeas : pessimisticMove 2 f ∈ feasibleSet B :=
      ⟨⟨h1l, h1u⟩, ⟨h21, h22, h2s⟩, ⟨hopt_f.1, hopt_f.2.2.1, hopt_f.2.2.2.2⟩,
        ⟨h41, h42, h4s⟩, ⟨h5l, h5u⟩⟩
    have hcap_p : CappedByNeighbors 2 f (pessimisticMove 2 f) := ⟨hopt_f.2.1, hopt_f.2.2.2.1⟩
    have hmax : ∀ h : Profile, SameOtherPlayers 2 f h → h ∈ feasibleSet B → CappedByNeighbors 2 f h →
        playerUtil 2 h ≤ playerUtil 2 (pessimisticMove 2 f) := by
      intro h hsame hhf hcap
      rcases hsame with ⟨hs1, hs21, hs222⟩
      rcases hcap with ⟨hc1, hc2⟩
      simp only [playerUtil, realizedProfile, pessimisticMove, hs1, hs21, hs222,
        min_eq_right hc1, min_eq_left hc2, min_eq_right hopt_f.2.1, min_eq_left hopt_f.2.2.2.1]
      exact hopt_max h.2.2.1.1 h.2.2.1.2 hhf.2.2.1.1 hc1 hhf.2.2.1.2.1 hc2 hhf.2.2.1.2.2
    refine ⟨⟨⟨rfl, rfl, rfl⟩, hfeas, hcap_p, hmax⟩, ?_⟩
    intro g hsame hgf hcap hgmax
    have hge := hgmax (pessimisticMove 2 f) ⟨rfl, rfl, rfl⟩ hfeas hcap_p
    rcases hsame with ⟨hs1, hs21, hs222⟩
    rcases hcap with ⟨hc1, hc2⟩
    simp only [playerUtil, realizedProfile, pessimisticMove, hs1, hs21, hs222,
      min_eq_right hc1, min_eq_left hc2, min_eq_right hopt_f.2.1, min_eq_left hopt_f.2.2.2.1] at hge
    obtain ⟨hg32, hg34⟩ := hopt_uniq g.2.2.1.1 g.2.2.1.2 hgf.2.2.1.1 hc1 hgf.2.2.1.2.1 hc2 hgf.2.2.1.2.2 hge
    rcases g with ⟨g1, g21, ⟨g32, g34⟩, g222⟩
    simp only at hs1 hs21 hs222 hg32 hg34
    simp only [pessimisticMove, hs1, hs21, hs222, hg32, hg34]
  · -- Player 4 (middle, weights 8/15 and 7/15)
    obtain ⟨hopt_f, hopt_max, hopt_uniq⟩ :=
      middle_opt_unique (w₁ := 8 / 15) (w₂ := 7 / 15) (c₁ := f.2.2.1.2) (c₂ := f.2.2.2.2)
        (by norm_num) (by norm_num) (by norm_num) h32 h5l
    have ha1 : (3 : ℝ) * (8 / 15) - 1 = 3 / 5 := by norm_num
    have ha2 : (3 : ℝ) * (7 / 15) - 1 = 2 / 5 := by norm_num
    simp only [ha1, ha2] at hopt_f hopt_max hopt_uniq
    have hfeas : pessimisticMove 3 f ∈ feasibleSet B :=
      ⟨⟨h1l, h1u⟩, ⟨h21, h22, h2s⟩, ⟨h31, h32, h3s⟩,
        ⟨hopt_f.1, hopt_f.2.2.1, hopt_f.2.2.2.2⟩, ⟨h5l, h5u⟩⟩
    have hcap_p : CappedByNeighbors 3 f (pessimisticMove 3 f) := ⟨hopt_f.2.1, hopt_f.2.2.2.1⟩
    have hmax : ∀ h : Profile, SameOtherPlayers 3 f h → h ∈ feasibleSet B → CappedByNeighbors 3 f h →
        playerUtil 3 h ≤ playerUtil 3 (pessimisticMove 3 f) := by
      intro h hsame hhf hcap
      rcases hsame with ⟨hs1, hs21, hs221, hs5⟩
      rcases hcap with ⟨hc1, hc2⟩
      simp only [playerUtil, realizedProfile, pessimisticMove, hs1, hs21, hs221, hs5,
        min_eq_right hc1, min_eq_left hc2, min_eq_right hopt_f.2.1, min_eq_left hopt_f.2.2.2.1]
      exact hopt_max h.2.2.2.1.1 h.2.2.2.1.2 hhf.2.2.2.1.1 hc1 hhf.2.2.2.1.2.1 hc2 hhf.2.2.2.1.2.2
    refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, hfeas, hcap_p, hmax⟩, ?_⟩
    intro g hsame hgf hcap hgmax
    have hge := hgmax (pessimisticMove 3 f) ⟨rfl, rfl, rfl, rfl⟩ hfeas hcap_p
    rcases hsame with ⟨hs1, hs21, hs221, hs5⟩
    rcases hcap with ⟨hc1, hc2⟩
    simp only [playerUtil, realizedProfile, pessimisticMove, hs1, hs21, hs221, hs5,
      min_eq_right hc1, min_eq_left hc2, min_eq_right hopt_f.2.1, min_eq_left hopt_f.2.2.2.1] at hge
    obtain ⟨hg43, hg45⟩ :=
      hopt_uniq g.2.2.2.1.1 g.2.2.2.1.2 hgf.2.2.2.1.1 hc1 hgf.2.2.2.1.2.1 hc2 hgf.2.2.2.1.2.2 hge
    rcases g with ⟨g1, g21, g221, ⟨g43, g45⟩, g5⟩
    simp only at hs1 hs21 hs221 hs5 hg43 hg45
    simp only [pessimisticMove, hs1, hs21, hs221, hs5, hg43, hg45]
  · -- Player 5 (leaf)
    have hfeas : pessimisticMove 4 f ∈ feasibleSet B := by
      dsimp [pessimisticMove, feasibleSet, simplex2]
      exact ⟨⟨h1l, h1u⟩, ⟨h21, h22, h2s⟩, ⟨h31, h32, h3s⟩, ⟨h41, h42, h4s⟩, ⟨h42, by linarith⟩⟩
    have hmax : ∀ h : Profile, SameOtherPlayers 4 f h → h ∈ feasibleSet B → CappedByNeighbors 4 f h →
        playerUtil 4 h ≤ playerUtil 4 (pessimisticMove 4 f) := by
      intro h hsame hhf hcap
      rcases hsame with ⟨hs1, hs21, hs221, hs2221⟩
      simp only [CappedByNeighbors] at hcap
      simp only [playerUtil, realizedProfile, pessimisticMove, hs1, hs21, hs221, hs2221, min_self]
      rw [min_eq_right hcap]
      exact util_monoOn hhf.2.2.2.2.1 hcap
    refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, hfeas, le_rfl, hmax⟩, ?_⟩
    intro g hsame hgf hcap hgmax
    have hge := hgmax (pessimisticMove 4 f) ⟨rfl, rfl, rfl, rfl⟩ hfeas le_rfl
    rcases hsame with ⟨hs1, hs21, hs221, hs2221⟩
    simp only [CappedByNeighbors] at hcap
    simp only [playerUtil, realizedProfile, pessimisticMove, hs1, hs21, hs221, hs2221,
      min_self, min_eq_right hcap] at hge
    have hg5 : g.2.2.2.2 = f.2.2.2.1.2 := by
      by_contra hne
      have hlt := util_strictMonoOn hgf.2.2.2.2.1 h42 (lt_of_le_of_ne hcap hne)
      linarith
    rcases g with ⟨g1, g21, g221, g2221, g5⟩
    simp only at hs1 hs21 hs221 hs2221 hg5
    simp only [pessimisticMove, hs1, hs21, hs221, hs2221, hg5]

lemma isBestResponse_iff_clamp_eq_pessimistic {B : ℝ} (hB : 1 ≤ B) {f : Profile}
    (hf : f ∈ feasibleSet B) (i : Fin 5) :
    IsBestResponse B i f ↔ clampPlayer i f = pessimisticMove i f := by
  obtain ⟨⟨hsame_p, hfeas_p, hcap_p, hmax_p⟩, huniq⟩ := pessimisticMove_unique_max hB hf i
  constructor
  · intro ⟨_, hbr⟩
    refine huniq (clampPlayer i f) (clampPlayer_sameOther i f) (clampPlayer_mem_feasible hf i)
      (clampPlayer_capped i f) ?_
    intro h hsame hhf _
    rw [playerUtil_clampPlayer]
    exact hbr h hhf hsame
  · intro hcl
    refine ⟨hf, fun f' hf' hsame => ?_⟩
    rw [← playerUtil_clampPlayer i f', ← playerUtil_clampPlayer i f, hcl]
    have hsame_c : SameOtherPlayers i f (clampPlayer i f') := by
      fin_cases i
      · simp only [SameOtherPlayers] at hsame; simp only [SameOtherPlayers, clampPlayer, hsame]
      · rcases hsame with ⟨h1, h2⟩; exact ⟨h1, h2⟩
      · rcases hsame with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
      · rcases hsame with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
      · rcases hsame with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
    have hcap_c : CappedByNeighbors i f (clampPlayer i f') := by
      fin_cases i
      · simp only [SameOtherPlayers] at hsame
        simp only [CappedByNeighbors, clampPlayer, hsame]; exact min_le_right _ _
      · rcases hsame with ⟨h1, h2⟩
        simp only [CappedByNeighbors, clampPlayer, h1, h2]; exact ⟨min_le_right _ _, min_le_right _ _⟩
      · rcases hsame with ⟨h1, h2, h3⟩
        simp only [CappedByNeighbors, clampPlayer, h1, h2, h3]; exact ⟨min_le_right _ _, min_le_right _ _⟩
      · rcases hsame with ⟨h1, h2, h3, h4⟩
        simp only [CappedByNeighbors, clampPlayer, h1, h2, h3, h4]; exact ⟨min_le_right _ _, min_le_right _ _⟩
      · rcases hsame with ⟨h1, h2, h3, h4⟩
        simp only [CappedByNeighbors, clampPlayer, h1, h2, h3, h4]; exact min_le_right _ _
    exact hmax_p (clampPlayer i f') hsame_c (clampPlayer_mem_feasible hf' i) hcap_c

lemma pessimisticMove_mem_feasible {B : ℝ} (hB : 1 ≤ B) {f : Profile} (hf : f ∈ feasibleSet B)
    (i : Fin 5) : pessimisticMove i f ∈ feasibleSet B :=
  (pessimisticMove_unique_max hB hf i).1.2.1

/-! ### Part 4: Uniform `Fin 60` Mover Selection -/

lemma card_fin60_mod_eq {m j : ℕ} (hm : 1 ≤ m) (hm5 : m ≤ 5) (hj : j < m) :
    (Finset.univ.filter (fun k : Fin 60 => k.val % m = j)).card = 60 / m := by
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  have hmul : (60 / m) * m = 60 := by
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hbij :
      (Finset.univ.filter (fun k : Fin 60 => k.val % m = j)).card =
        (Finset.univ : Finset (Fin (60 / m))).card := by
    refine Finset.card_nbij'
      (fun k => ⟨k.val / m, by have := k.isLt; rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> omega⟩)
      (fun q => ⟨q.val * m + j, by have := q.isLt; rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> omega⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro q _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      apply Fin.ext; dsimp only
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> omega
    · intro q _
      apply Fin.ext; dsimp only
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hbij, Finset.card_univ, Fintype.card_fin]

lemma pickFromNonempty_measure (S : Finset (Fin 5)) (i : Fin 5) (hi : i ∈ S) :
    (((60 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 60)))
      { k : Fin 60 | pickFromNonempty S k = some i }) = (S.card : ℝ≥0∞)⁻¹ := by
  have hm_pos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hm_le5 : S.card ≤ 5 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ S
      _ = 5 := by simp
  have hi_range : i ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨j, hj_eq⟩ := hi_range
  have hset : { k : Fin 60 | pickFromNonempty S k = some i } =
      (Finset.univ.filter (fun k : Fin 60 => k.val % S.card = j.val) : Set (Fin 60)) := by
    ext k
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      pickFromNonempty, dite_eq_left hm_pos, Option.some.injEq]
    constructor
    · intro hk
      rw [← hj_eq] at hk
      have heq := (S.orderEmbOfFin rfl).injective hk
      exact congr_arg Fin.val heq
    · intro hk
      have hfin : (⟨k.val % S.card, Nat.mod_lt _ hm_pos⟩ : Fin S.card) = j := Fin.ext hk
      rw [hfin, hj_eq]
  rw [hset]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset,
    card_fin60_mod_eq hm_pos hm_le5 j.isLt]
  have hmul_nat : (60 / S.card) * S.card = 60 := by
    have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
    rcases hcases with h | h | h | h | h <;> rw [h]
  have hmul_enn : ((60 / S.card : ℕ) : ℝ≥0∞) * (S.card : ℝ≥0∞) = 60 := by
    exact_mod_cast hmul_nat
  have hm_ne0 : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hm_top : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h60_ne0 : (60 : ℝ≥0∞) ≠ 0 := by norm_num
  have h60_top : (60 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc (60 : ℝ≥0∞)⁻¹ * ((60 / S.card : ℕ) : ℝ≥0∞)
      = (60 : ℝ≥0∞)⁻¹ * ((60 / S.card : ℕ) : ℝ≥0∞) * ((S.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hm_ne0 hm_top, mul_one]
    _ = (60 : ℝ≥0∞)⁻¹ * (((60 / S.card : ℕ) : ℝ≥0∞) * (S.card : ℝ≥0∞)) * (S.card : ℝ≥0∞)⁻¹ := by
        rw [mul_assoc, mul_assoc, ← mul_assoc ((60 / S.card : ℕ) : ℝ≥0∞), ← mul_assoc]
    _ = (60 : ℝ≥0∞)⁻¹ * 60 * (S.card : ℝ≥0∞)⁻¹ := by rw [hmul_enn]
    _ = (S.card : ℝ≥0∞)⁻¹ := by rw [ENNReal.inv_mul_cancel h60_ne0 h60_top, one_mul]

lemma isProbabilityMeasure_unifFin60 :
    IsProbabilityMeasure ((60 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 60))) := by
  constructor
  simp only [Measure.smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
    Finset.card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma isProbabilityMeasure_unifFin5 :
    IsProbabilityMeasure ((5 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 5))) := by
  constructor
  simp only [Measure.smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
    Finset.card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma isProbabilityMeasure_p1CoinMeasure : IsProbabilityMeasure p1CoinMeasure := by
  have : IsProbabilityMeasure ((60 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 60))) :=
    isProbabilityMeasure_unifFin60
  unfold p1CoinMeasure
  infer_instance

lemma isProbabilityMeasure_p2CoinMeasure : IsProbabilityMeasure p2CoinMeasure := by
  have : IsProbabilityMeasure ((5 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 5))) :=
    isProbabilityMeasure_unifFin5
  unfold p2CoinMeasure
  infer_instance

/-! ### Part 5: Claim C0 (`game_wellPosed_and_bestResponse_char`) -/

/-- Claim C0 (well-posedness): utility properties, existence & uniqueness of the realized-vector
maximizer `x^i(f) = pessimisticMove i f`, best-response characterization, exact uniform P1
mover selection, and well-posedness/full support of `uniformInitLaw B`. -/
theorem game_wellPosed_and_bestResponse_char (B : ℝ) (hB : 1 ≤ B) :
    (util 0 = 0 ∧ (∀ x : ℝ, 0 ≤ x → 0 ≤ util x) ∧
      StrictMonoOn util (Ici 0) ∧ ConcaveOn ℝ (Ici 0) util ∧
      StrictConcaveOn ℝ (Icc 0 1) util ∧
      ∀ x : ℝ, HasDerivAt util (if x ≤ 1 then 2 - x else 1) x) ∧
    (∀ f ∈ feasibleSet B, ∀ i : Fin 5,
      (∃! g : Profile,
        SameOtherPlayers i f g ∧ g ∈ feasibleSet B ∧ CappedByNeighbors i f g ∧
        ∀ h : Profile, SameOtherPlayers i f h → h ∈ feasibleSet B → CappedByNeighbors i f h →
          playerUtil i h ≤ playerUtil i g) ∧
      (SameOtherPlayers i f (pessimisticMove i f) ∧
        pessimisticMove i f ∈ feasibleSet B ∧
        CappedByNeighbors i f (pessimisticMove i f) ∧
        ∀ h : Profile, SameOtherPlayers i f h → h ∈ feasibleSet B → CappedByNeighbors i f h →
          playerUtil i h ≤ playerUtil i (pessimisticMove i f)) ∧
      (IsBestResponse B i f ↔ clampPlayer i f = pessimisticMove i f)) ∧
    (∀ (S : Finset (Fin 5)) (i : Fin 5), i ∈ S →
      (((60 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 60)))
        { k : Fin 60 | pickFromNonempty S k = some i }) = (S.card : ℝ≥0∞)⁻¹) ∧
    (IsProbabilityMeasure (uniformInitLaw B) ∧ HasFullSupportOn B (uniformInitLaw B)) := by
  have hB_pos : 0 < B := by linarith
  refine ⟨⟨util_zero, fun _ hx => util_nonneg hx, util_strictMonoOn, util_concaveOn,
      util_strictConcaveOn, util_hasDerivAt⟩, ?_, pickFromNonempty_measure,
      ⟨isProbabilityMeasure_uniformInitLaw hB_pos, hasFullSupportOn_uniformInitLaw hB_pos⟩⟩
  intro f hf i
  obtain ⟨hp, huniq⟩ := pessimisticMove_unique_max hB hf i
  refine ⟨⟨pessimisticMove i f, hp, fun g hg => huniq g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2⟩,
    hp, isBestResponse_iff_clamp_eq_pessimistic hB hf i⟩

end ResourceAllocGame

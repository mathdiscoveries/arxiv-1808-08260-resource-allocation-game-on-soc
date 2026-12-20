/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ResourceAllocGame.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Initial Law `μ_unif` and Exact Measures of `I_A`, `I_B`, `L`

Computes exact 1D and 2D Lebesgue measures on `[0, B]` and `simplex2`, proves
`IsProbabilityMeasure (uniformInitLaw B)` and `HasFullSupportOn B (uniformInitLaw B)`,
and evaluates `uniformInitLaw B` on `setIA B`, `setIB B`, and `setL B`.
-/

@[expose] public section

open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set

namespace ResourceAllocGame

/-- Normalized uniform measure on `[0, B]` for a leaf player. -/
noncomputable def leafUnif (B : ℝ) : Measure ℝ :=
  (ENNReal.ofReal B)⁻¹ • volume.restrict (Icc 0 B)

/-- Normalized uniform measure on `simplex2` for a middle player. -/
noncomputable def midUnif : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (1 / 2 : ℝ))⁻¹ • (volume.prod volume).restrict simplex2

lemma uniformInitLaw_eq (B : ℝ) :
    uniformInitLaw B =
      (leafUnif B).prod (midUnif.prod (midUnif.prod (midUnif.prod (leafUnif B)))) := rfl

lemma measurableSet_simplex2 : MeasurableSet simplex2 := by
  have h1 : MeasurableSet { p : ℝ × ℝ | (0 : ℝ) ≤ p.1 } :=
    measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet { p : ℝ × ℝ | (0 : ℝ) ≤ p.2 } :=
    measurableSet_le measurable_const measurable_snd
  have h3 : MeasurableSet { p : ℝ × ℝ | p.1 + p.2 ≤ (1 : ℝ) } :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  exact h1.inter (h2.inter h3)

lemma measurableSet_feasibleSet (B : ℝ) : MeasurableSet (feasibleSet B) :=
  measurableSet_Icc.prod
    (measurableSet_simplex2.prod
      (measurableSet_simplex2.prod
        (measurableSet_simplex2.prod measurableSet_Icc)))

lemma isProbabilityMeasure_leafUnif {B : ℝ} (hB : 0 < B) :
    IsProbabilityMeasure (leafUnif B) := by
  constructor
  simp only [leafUnif, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top

lemma leafUnif_Icc {B : ℝ} (hB : 0 < B) : leafUnif B (Icc 0 B) = 1 := by
  simp only [leafUnif, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
    inter_self, Real.volume_Icc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hB).ne' ENNReal.ofReal_ne_top

lemma leafUnif_gt {B c : ℝ} (hB : 0 < B) (hc0 : 0 ≤ c) (_hcB : c ≤ B) :
    leafUnif B { x : ℝ | x ∈ Icc 0 B ∧ c < x } = ENNReal.ofReal (1 - c / B) := by
  have hset : { x : ℝ | x ∈ Icc 0 B ∧ c < x } = Ioc c B := by
    ext x; simp only [mem_ofPred_eq, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨_, hxB⟩, hcx⟩; exact ⟨hcx, hxB⟩
    · rintro ⟨hcx, hxB⟩; exact ⟨⟨hc0.trans hcx.le, hxB⟩, hcx⟩
  rw [hset]
  have hsub : Ioc c B ∩ Icc 0 B = Ioc c B := inter_eq_left.mpr fun x hx => ⟨hc0.trans hx.1.le, hx.2⟩
  simp only [leafUnif, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
    hsub, Real.volume_Ioc]
  rw [← ENNReal.ofReal_inv_of_pos hB, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hB.ne']

/-- Exact area integral `∫⁻ x in Icc a (1 - b), ENNReal.ofReal (1 - x - b) = ENNReal.ofReal ((1 - a - b)² / 2)`. -/
private lemma lintegral_triangle_slice {a b : ℝ} (hab : a + b ≤ 1) :
    ∫⁻ x in Icc a (1 - b), ENNReal.ofReal (1 - x - b) ∂volume =
      ENNReal.ofReal ((1 - a - b) ^ 2 / 2) := by
  have hle : a ≤ 1 - b := by linarith
  have hcont : ContinuousOn (fun x : ℝ => 1 - x - b) (Icc a (1 - b)) := by
    exact ((continuousOn_const.sub continuousOn_id).sub continuousOn_const)
  have hint : IntegrableOn (fun x : ℝ => 1 - x - b) (Icc a (1 - b)) volume :=
    hcont.integrableOn_compact isCompact_Icc
  have hnn : ∀ᵐ x ∂(volume.restrict (Icc a (1 - b))), 0 ≤ 1 - x - b := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_
    linarith [hx.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hIoc : ∫ x in Icc a (1 - b), (1 - x - b) = ∫ x in Ioc a (1 - b), (1 - x - b) :=
    setIntegral_congr_set Ioc_ae_eq_Icc.symm
  rw [hIoc, ← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ x ∈ uIcc a (1 - b),
      HasDerivAt (fun t : ℝ => -(1 - t - b) ^ 2 / 2) (1 - x - b) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => 1 - t - b) (0 - 1 - 0) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).sub (hasDerivAt_const x b)
    have h2 : HasDerivAt (fun t : ℝ => -(1 - t - b) ^ 2 / 2)
        (-(2 * (1 - x - b) ^ (2 - 1) * (0 - 1 - 0)) / 2) x :=
      ((h1.pow 2).neg).div_const 2
    convert h2 using 1; ring
  have hint_iv : IntervalIntegrable (fun x : ℝ => 1 - x - b) volume a (1 - b) :=
    (hcont.mono (by rw [uIcc_of_le hle])).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
  ring

/-- Exact 2D Lebesgue measure of the sub-triangle `{p ∈ Δ | a < p.1 ∧ b < p.2}` (open or closed). -/
lemma volume_prod_simplex_open {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a + b ≤ 1) :
    (volume.prod volume) { p : ℝ × ℝ | a < p.1 ∧ b < p.2 ∧ p.1 + p.2 < 1 } =
      ENNReal.ofReal ((1 - a - b) ^ 2 / 2) := by
  set S : Set (ℝ × ℝ) := { p : ℝ × ℝ | a < p.1 ∧ b < p.2 ∧ p.1 + p.2 < 1 }
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  rw [Measure.prod_apply hS_meas]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      (Ioo a (1 - b)).indicator (fun x => ENNReal.ofReal (1 - x - b)) x := by
    intro x
    by_cases hx : x ∈ Ioo a (1 - b)
    · have hpre : Prod.mk x ⁻¹' S = Ioo b (1 - x) := by
        ext y; simp only [mem_preimage, S, mem_ofPred_eq, mem_Ioo]
        constructor
        · rintro ⟨_, hby, hxy⟩; exact ⟨hby, by linarith⟩
        · rintro ⟨hby, hyx⟩; exact ⟨hx.1, hby, by linarith⟩
      rw [hpre, Real.volume_Ioo, Set.indicator_of_mem hx]
    · have hpre : Prod.mk x ⁻¹' S = ∅ := by
        ext y; simp only [mem_preimage, S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hax, hby, hxy⟩
        exact hx ⟨hax, by linarith⟩
      rw [hpre, measure_empty, Set.indicator_of_notMem hx]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioo]
  have hae : volume.restrict (Ioo a (1 - b)) = volume.restrict (Icc a (1 - b)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [hae]
  exact lintegral_triangle_slice hab

lemma volume_prod_simplex_closed {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a + b ≤ 1) :
    (volume.prod volume) { p : ℝ × ℝ | a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 ≤ 1 } =
      ENNReal.ofReal ((1 - a - b) ^ 2 / 2) := by
  set S : Set (ℝ × ℝ) := { p : ℝ × ℝ | a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 ≤ 1 }
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  rw [Measure.prod_apply hS_meas]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      (Icc a (1 - b)).indicator (fun x => ENNReal.ofReal (1 - x - b)) x := by
    intro x
    by_cases hx : x ∈ Icc a (1 - b)
    · have hpre : Prod.mk x ⁻¹' S = Icc b (1 - x) := by
        ext y; simp only [mem_preimage, S, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨_, hby, hxy⟩; exact ⟨hby, by linarith⟩
        · rintro ⟨hby, hyx⟩; exact ⟨hx.1, hby, by linarith⟩
      rw [hpre, Real.volume_Icc, Set.indicator_of_mem hx]
    · have hpre : Prod.mk x ⁻¹' S = ∅ := by
        ext y; simp only [mem_preimage, S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hax, hby, hxy⟩
        exact hx ⟨hax, by linarith⟩
      rw [hpre, measure_empty, Set.indicator_of_notMem hx]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc]
  exact lintegral_triangle_slice hab

lemma volume_prod_simplex_between {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    {T : Set (ℝ × ℝ)}
    (hlo : { p : ℝ × ℝ | a < p.1 ∧ b < p.2 ∧ p.1 + p.2 < 1 } ⊆ T)
    (hhi : T ⊆ { p : ℝ × ℝ | a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 ≤ 1 }) :
    (volume.prod volume) T = ENNReal.ofReal ((1 - a - b) ^ 2 / 2) := by
  apply le_antisymm
  · exact (measure_mono hhi).trans_eq (volume_prod_simplex_closed ha hb hab)
  · exact (volume_prod_simplex_open ha hb hab).symm.trans_le (measure_mono hlo)

lemma volume_prod_simplex2 : (volume.prod volume) simplex2 = ENNReal.ofReal (1 / 2 : ℝ) := by
  have h := volume_prod_simplex_closed (a := 0) (b := 0) le_rfl le_rfl (by norm_num)
  rw [show ((1 : ℝ) - 0 - 0) ^ 2 / 2 = 1 / 2 by norm_num] at h
  exact h

lemma isProbabilityMeasure_midUnif : IsProbabilityMeasure midUnif := by
  constructor
  simp only [midUnif, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_prod_simplex2]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top

lemma midUnif_simplex2 : midUnif simplex2 = 1 := by
  simp only [midUnif, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_simplex2,
    inter_self, volume_prod_simplex2]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ENNReal.ofReal_ne_top

lemma midUnif_between {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    {T : Set (ℝ × ℝ)} (hT_meas : MeasurableSet T) (hT_sub : T ⊆ simplex2)
    (hlo : { p : ℝ × ℝ | a < p.1 ∧ b < p.2 ∧ p.1 + p.2 < 1 } ⊆ T)
    (hhi : T ⊆ { p : ℝ × ℝ | a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 ≤ 1 }) :
    midUnif T = ENNReal.ofReal ((1 - a - b) ^ 2) := by
  simp only [midUnif, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hT_meas,
    inter_eq_left.mpr hT_sub, volume_prod_simplex_between ha hb hab hlo hhi]
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma isProbabilityMeasure_uniformInitLaw {B : ℝ} (hB : 0 < B) :
    IsProbabilityMeasure (uniformInitLaw B) := by
  have : IsProbabilityMeasure (leafUnif B) := isProbabilityMeasure_leafUnif hB
  have : IsProbabilityMeasure midUnif := isProbabilityMeasure_midUnif
  rw [uniformInitLaw_eq]
  infer_instance

lemma leafUnif_pos_of_open {B : ℝ} (hB : 0 < B) {U : Set ℝ} (hU : IsOpen U)
    (hne : (U ∩ Icc 0 B).Nonempty) : 0 < leafUnif B (U ∩ Icc 0 B) := by
  rcases hne with ⟨x, hxU, hx0, hxB⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  -- Nudge `x` slightly toward `B / 2` so a small open interval fits inside `U ∩ Icc 0 B`
  set t : ℝ := min (1 / 2 : ℝ) (r / (2 * B))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_r : t ≤ r / (2 * B) := min_le_right _ _
  set x' : ℝ := (1 - t) * x + t * (B / 2)
  have hdist : |x' - x| ≤ r / 2 := by
    have hdiff : x' - x = t * (B / 2 - x) := by dsimp [x']; ring
    rw [hdiff, abs_mul, abs_of_pos ht_pos]
    have hbx : |B / 2 - x| ≤ B := by
      rw [abs_le]; constructor <;> linarith
    have htB : t * B ≤ r / 2 := by
      have h1 := mul_le_mul_of_nonneg_right ht_le_r hB.le
      have h2 : r / (2 * B) * B = r / 2 := by field_simp [hB.ne']
      linarith
    nlinarith [abs_nonneg (B / 2 - x)]
  set δ : ℝ := min (t * B / 4) (r / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hsub : Ioo (x' - δ) (x' + δ) ⊆ U ∩ Icc 0 B := by
    intro y hy
    have hδ1 : δ ≤ t * B / 4 := min_le_left _ _
    have hδ2 : δ ≤ r / 4 := min_le_right _ _
    refine ⟨hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      have h1 : |y - x'| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have htri : |y - x| ≤ |y - x'| + |x' - x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (y - x') (x' - x)
      linarith
    · have : 0 ≤ (1 - t) * x := mul_nonneg (by linarith) hx0
      dsimp [x'] at hy; linarith [hy.1]
    · have : (1 - t) * x ≤ (1 - t) * B := mul_le_mul_of_nonneg_left hxB (by linarith)
      dsimp [x'] at hy; linarith [hy.2]
  have hpos_vol : 0 < leafUnif B (Ioo (x' - δ) (x' + δ)) := by
    have hsubI : Ioo (x' - δ) (x' + δ) ⊆ Icc 0 B := hsub.trans inter_subset_right
    simp only [leafUnif, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsubI, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact hpos_vol.trans_le (measure_mono hsub)

lemma midUnif_pos_of_open {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : (U ∩ simplex2).Nonempty) : 0 < midUnif (U ∩ simplex2) := by
  rcases hne with ⟨⟨x, y⟩, hxyU, hx0, hy0, hxy1⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, hyU₂, hUprod⟩ := isOpen_prod_iff.mp hU x y hxyU
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hU₁ x hxU₁
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hU₂ y hyU₂
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  -- Nudge `(x, y)` toward the interior centroid `(1/3, 1/3)` of `simplex2`
  set t : ℝ := min (1 / 2 : ℝ) (r / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_r : t ≤ r / 4 := min_le_right _ _
  set x' : ℝ := (1 - t) * x + t * (1 / 3 : ℝ)
  set y' : ℝ := (1 - t) * y + t * (1 / 3 : ℝ)
  set δ : ℝ := min (t / 12) (r / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hsub : Ioo (x' - δ) (x' + δ) ×ˢ Ioo (y' - δ) (y' + δ) ⊆ U ∩ simplex2 := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hδ1 : δ ≤ t / 12 := min_le_left _ _
    have hδ2 : δ ≤ r / 4 := min_le_right _ _
    have hx_le1 : x ≤ 1 := by linarith
    have hy_le1 : y ≤ 1 := by linarith
    refine ⟨hUprod ⟨hb₁ ?_, hb₂ ?_⟩, ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      have h1 : |u - x'| < δ := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h2 : |x' - x| ≤ t := by
        have hdiff : x' - x = t * (1 / 3 - x) := by dsimp [x']; ring
        rw [hdiff, abs_mul, abs_of_pos ht_pos]
        have : |1 / 3 - x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
      have htri : |u - x| ≤ |u - x'| + |x' - x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (u - x') (x' - x)
      linarith [min_le_left r₁ r₂]
    · rw [Metric.mem_ball, Real.dist_eq]
      have h1 : |v - y'| < δ := abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have h2 : |y' - y| ≤ t := by
        have hdiff : y' - y = t * (1 / 3 - y) := by dsimp [y']; ring
        rw [hdiff, abs_mul, abs_of_pos ht_pos]
        have : |1 / 3 - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
      have htri : |v - y| ≤ |v - y'| + |y' - y| := by
        simpa [sub_add_sub_cancel] using abs_add_le (v - y') (y' - y)
      linarith [min_le_right r₁ r₂]
    · have : 0 ≤ (1 - t) * x := mul_nonneg (by linarith) hx0
      dsimp [x'] at hu; linarith [hu.1]
    · have : 0 ≤ (1 - t) * y := mul_nonneg (by linarith) hy0
      dsimp [y'] at hv; linarith [hv.1]
    · have : (1 - t) * (x + y) ≤ 1 - t := by nlinarith
      dsimp [x', y'] at hu hv; linarith [hu.2, hv.2]
  have hpos_vol : 0 < midUnif (Ioo (x' - δ) (x' + δ) ×ˢ Ioo (y' - δ) (y' + δ)) := by
    have hsubS : Ioo (x' - δ) (x' + δ) ×ˢ Ioo (y' - δ) (y' + δ) ⊆ simplex2 :=
      hsub.trans inter_subset_right
    have hm : MeasurableSet (Ioo (x' - δ) (x' + δ) ×ˢ Ioo (y' - δ) (y' + δ)) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    simp only [midUnif, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hm,
      inter_eq_left.mpr hsubS, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        (ENNReal.ofReal_pos.mpr (by linarith)).ne').ne'
  exact hpos_vol.trans_le (measure_mono hsub)

lemma hasFullSupportOn_uniformInitLaw {B : ℝ} (hB : 0 < B) :
    HasFullSupportOn B (uniformInitLaw B) := by
  have : IsProbabilityMeasure (leafUnif B) := isProbabilityMeasure_leafUnif hB
  have : IsProbabilityMeasure midUnif := isProbabilityMeasure_midUnif
  have : IsProbabilityMeasure (uniformInitLaw B) := isProbabilityMeasure_uniformInitLaw hB
  constructor
  · rw [measure_compl (measurableSet_feasibleSet B) (measure_ne_top _ _), measure_univ,
      uniformInitLaw_eq, feasibleSet,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      leafUnif_Icc hB, midUnif_simplex2]
    simp
  · intro U hU hne
    rcases hne with ⟨⟨x1, x2, x3, x4, x5⟩, hfU, hx1, hx2, hx3, hx4, hx5⟩
    obtain ⟨U1, V1, hU1, hV1, hx1U, hv1, hsub1⟩ := isOpen_prod_iff.mp hU x1 (x2, x3, x4, x5) hfU
    obtain ⟨U2, V2, hU2, hV2, hx2U, hv2, hsub2⟩ := isOpen_prod_iff.mp hV1 x2 (x3, x4, x5) hv1
    obtain ⟨U3, V3, hU3, hV3, hx3U, hv3, hsub3⟩ := isOpen_prod_iff.mp hV2 x3 (x4, x5) hv2
    obtain ⟨U4, U5, hU4, hU5, hx4U, hx5U, hsub4⟩ := isOpen_prod_iff.mp hV3 x4 x5 hv3
    have hbox :
        (U1 ∩ Icc 0 B) ×ˢ ((U2 ∩ simplex2) ×ˢ ((U3 ∩ simplex2) ×ˢ
          ((U4 ∩ simplex2) ×ˢ (U5 ∩ Icc 0 B)))) ⊆ U ∩ feasibleSet B := by
      rintro ⟨y1, y2, y3, y4, y5⟩ ⟨⟨hy1U, hy1F⟩, ⟨hy2U, hy2F⟩, ⟨hy3U, hy3F⟩, ⟨hy4U, hy4F⟩, ⟨hy5U, hy5F⟩⟩
      exact ⟨hsub1 ⟨hy1U, hsub2 ⟨hy2U, hsub3 ⟨hy3U, hsub4 ⟨hy4U, hy5U⟩⟩⟩⟩,
        ⟨hy1F, hy2F, hy3F, hy4F, hy5F⟩⟩
    have hpos :
        0 < uniformInitLaw B
          ((U1 ∩ Icc 0 B) ×ˢ ((U2 ∩ simplex2) ×ˢ ((U3 ∩ simplex2) ×ˢ
            ((U4 ∩ simplex2) ×ˢ (U5 ∩ Icc 0 B))))) := by
      rw [uniformInitLaw_eq, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      have p1 := leafUnif_pos_of_open hB hU1 ⟨x1, hx1U, hx1⟩
      have p2 := midUnif_pos_of_open hU2 ⟨x2, hx2U, hx2⟩
      have p3 := midUnif_pos_of_open hU3 ⟨x3, hx3U, hx3⟩
      have p4 := midUnif_pos_of_open hU4 ⟨x4, hx4U, hx4⟩
      have p5 := leafUnif_pos_of_open hB hU5 ⟨x5, hx5U, hx5⟩
      exact ENNReal.mul_pos p1.ne'
        (ENNReal.mul_pos p2.ne'
          (ENNReal.mul_pos p3.ne' (ENNReal.mul_pos p4.ne' p5.ne').ne').ne').ne'
    exact hpos.trans_le (measure_mono hbox)

/-- Openness and non-emptiness of `I_A`, `I_B`, `L`, yielding positive mass under any full-support law. -/
lemma setIA_pos_of_fullSupport {B : ℝ} (hB : 1 ≤ B) {μ : Measure Profile}
    (hsupp : HasFullSupportOn B μ) : 0 < μ (setIA B) := by
  let U : Set Profile :=
    { f : Profile | (1 / 2 : ℝ) < f.2.1.2 ∧ (1 / 2 : ℝ) < f.2.2.2.1.1 ∧
      f.2.2.1.1 + f.2.2.1.2 < 1 ∧ (1 / 2 : ℝ) < f.2.2.2.2 ∧ (4 / 5 : ℝ) < f.1 }
  have hU_open : IsOpen U := by
    have c1 : Continuous (fun f : Profile => f.1) := continuous_fst
    have c2 : Continuous (fun f : Profile => f.2.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_snd)
    have c31 : Continuous (fun f : Profile => f.2.2.1.1) :=
      continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have c32 : Continuous (fun f : Profile => f.2.2.1.2) :=
      continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have c41 : Continuous (fun f : Profile => f.2.2.2.1.1) :=
      continuous_fst.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have c5 : Continuous (fun f : Profile => f.2.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    exact (isOpen_lt continuous_const c2).inter
      ((isOpen_lt continuous_const c41).inter
        ((isOpen_lt (c31.add c32) continuous_const).inter
          ((isOpen_lt continuous_const c5).inter (isOpen_lt continuous_const c1))))
  have hne : (U ∩ feasibleSet B).Nonempty := by
    refine ⟨((9 / 10 : ℝ), ((1 / 10 : ℝ), (3 / 5 : ℝ)), ((1 / 5 : ℝ), (1 / 5 : ℝ)),
      ((3 / 5 : ℝ), (1 / 10 : ℝ)), (3 / 5 : ℝ)), ?_, ?_⟩
    · dsimp [U]; norm_num
    · refine ⟨⟨by norm_num, by linarith⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
        ⟨by norm_num, by linarith⟩⟩
  have heq : setIA B = U ∩ feasibleSet B := by
    ext f; simp [setIA, U, and_comm]
  rw [heq]
  exact hsupp.2 U hU_open hne

lemma setIB_pos_of_fullSupport {B : ℝ} (hB : 1 ≤ B) {μ : Measure Profile}
    (hsupp : HasFullSupportOn B μ) : 0 < μ (setIB B) := by
  let U : Set Profile :=
    { f : Profile | (1 / 5 : ℝ) < f.2.2.1.1 ∧ (3 / 5 : ℝ) < f.2.2.1.2 ∧
      f.2.1.1 < (4 / 5 : ℝ) ∧ (4 / 5 : ℝ) < f.1 ∧
      f.2.2.2.1.2 < (2 / 5 : ℝ) ∧ (2 / 5 : ℝ) < f.2.2.2.2 }
  have hU_open : IsOpen U := by
    have c1 : Continuous (fun f : Profile => f.1) := continuous_fst
    have c21 : Continuous (fun f : Profile => f.2.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_snd)
    have c31 : Continuous (fun f : Profile => f.2.2.1.1) :=
      continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have c32 : Continuous (fun f : Profile => f.2.2.1.2) :=
      continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have c42 : Continuous (fun f : Profile => f.2.2.2.1.2) :=
      continuous_snd.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have c5 : Continuous (fun f : Profile => f.2.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    exact (isOpen_lt continuous_const c31).inter
      ((isOpen_lt continuous_const c32).inter
        ((isOpen_lt c21 continuous_const).inter
          ((isOpen_lt continuous_const c1).inter
            ((isOpen_lt c42 continuous_const).inter (isOpen_lt continuous_const c5)))))
  have hne : (U ∩ feasibleSet B).Nonempty := by
    refine ⟨((9 / 10 : ℝ), ((1 / 10 : ℝ), (1 / 10 : ℝ)), ((1 / 4 : ℝ), (13 / 20 : ℝ)),
      ((1 / 10 : ℝ), (1 / 10 : ℝ)), (1 / 2 : ℝ)), ?_, ?_⟩
    · dsimp [U]; norm_num
    · refine ⟨⟨by norm_num, by linarith⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
        ⟨by norm_num, by linarith⟩⟩
  have heq : setIB B = U ∩ feasibleSet B := by
    ext f; simp [setIB, U, and_comm]
  rw [heq]
  exact hsupp.2 U hU_open hne

/-- Exact uniform measure `μ_unif(I_A) = (1/16)(1 - 1/(2B))(1 - 4/(5B))`. -/
lemma uniformInitLaw_setIA {B : ℝ} (hB : 1 ≤ B) :
    uniformInitLaw B (setIA B) =
      ENNReal.ofReal ((1 / 16 : ℝ) * (1 - 1 / (2 * B)) * (1 - 4 / (5 * B))) := by
  have hB_pos : 0 < B := by linarith
  have : IsProbabilityMeasure (leafUnif B) := isProbabilityMeasure_leafUnif hB_pos
  have : IsProbabilityMeasure midUnif := isProbabilityMeasure_midUnif
  have hprod :
      setIA B =
        { x : ℝ | x ∈ Icc 0 B ∧ (4 / 5 : ℝ) < x } ×ˢ
        ({ p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 2 : ℝ) < p.2 } ×ˢ
        ({ p : ℝ × ℝ | p ∈ simplex2 ∧ p.1 + p.2 < 1 } ×ˢ
        ({ p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 2 : ℝ) < p.1 } ×ˢ
        { x : ℝ | x ∈ Icc 0 B ∧ (1 / 2 : ℝ) < x }))) := by
    ext ⟨x1, x2, x3, x4, x5⟩
    simp only [setIA, feasibleSet, mem_ofPred_eq, mem_prod]
    tauto
  rw [hprod, uniformInitLaw_eq, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod]
  have h1 := leafUnif_gt hB_pos (by norm_num : (0 : ℝ) ≤ 4 / 5) (by linarith)
  have h5 := leafUnif_gt hB_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)
  have h2 : midUnif { p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 2 : ℝ) < p.2 } =
      ENNReal.ofReal (1 / 4 : ℝ) := by
    have hm : MeasurableSet { p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 2 : ℝ) < p.2 } :=
      measurableSet_simplex2.inter (measurableSet_lt measurable_const measurable_snd)
    have h := midUnif_between (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num)
      hm (fun _ hp => hp.1)
      (fun p hp => ⟨⟨hp.1.le, by linarith [hp.2.1], hp.2.2.le⟩, hp.2.1⟩)
      (fun p hp => ⟨hp.1.1, hp.2.le, hp.1.2.2⟩)
    rw [show ((1 : ℝ) - 0 - 1 / 2) ^ 2 = 1 / 4 by norm_num] at h
    exact h
  have h3 : midUnif { p : ℝ × ℝ | p ∈ simplex2 ∧ p.1 + p.2 < 1 } = ENNReal.ofReal 1 := by
    have hm : MeasurableSet { p : ℝ × ℝ | p ∈ simplex2 ∧ p.1 + p.2 < 1 } :=
      measurableSet_simplex2.inter (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
    have h := midUnif_between (a := 0) (b := 0) le_rfl le_rfl (by norm_num)
      hm (fun _ hp => hp.1)
      (fun p hp => ⟨⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, hp.2.2⟩)
      (fun p hp => ⟨hp.1.1, hp.1.2.1, hp.1.2.2⟩)
    rw [show ((1 : ℝ) - 0 - 0) ^ 2 = 1 by norm_num] at h
    exact h
  have h4 : midUnif { p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 2 : ℝ) < p.1 } =
      ENNReal.ofReal (1 / 4 : ℝ) := by
    have hm : MeasurableSet { p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 2 : ℝ) < p.1 } :=
      measurableSet_simplex2.inter (measurableSet_lt measurable_const measurable_fst)
    have h := midUnif_between (a := 1 / 2) (b := 0) (by norm_num) le_rfl (by norm_num)
      hm (fun _ hp => hp.1)
      (fun p hp => ⟨⟨by linarith [hp.1], hp.2.1.le, hp.2.2.le⟩, hp.1⟩)
      (fun p hp => ⟨hp.2.le, hp.1.2.1, hp.1.2.2⟩)
    rw [show ((1 : ℝ) - 1 / 2 - 0) ^ 2 = 1 / 4 by norm_num] at h
    exact h
  rw [h1, h2, h3, h4, h5]
  have hn1 : 0 ≤ 1 - 4 / 5 / B := by
    have : 4 / 5 / B ≤ 4 / 5 := div_le_self (by norm_num) hB
    linarith
  have hn5 : 0 ≤ 1 - 1 / 2 / B := by
    have : 1 / 2 / B ≤ 1 / 2 := div_le_self (by norm_num) hB
    linarith
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hn1]
  congr 1; ring

/-- Exact uniform measure `μ_unif(I_B) = (384/15625)(1 - 4/(5B))(1 - 2/(5B))`. -/
lemma uniformInitLaw_setIB {B : ℝ} (hB : 1 ≤ B) :
    uniformInitLaw B (setIB B) =
      ENNReal.ofReal ((384 / 15625 : ℝ) * (1 - 4 / (5 * B)) * (1 - 2 / (5 * B))) := by
  have hB_pos : 0 < B := by linarith
  have : IsProbabilityMeasure (leafUnif B) := isProbabilityMeasure_leafUnif hB_pos
  have : IsProbabilityMeasure midUnif := isProbabilityMeasure_midUnif
  have hprod :
      setIB B =
        { x : ℝ | x ∈ Icc 0 B ∧ (4 / 5 : ℝ) < x } ×ˢ
        ({ p : ℝ × ℝ | p ∈ simplex2 ∧ p.1 < (4 / 5 : ℝ) } ×ˢ
        ({ p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 5 : ℝ) < p.1 ∧ (3 / 5 : ℝ) < p.2 } ×ˢ
        ({ p : ℝ × ℝ | p ∈ simplex2 ∧ p.2 < (2 / 5 : ℝ) } ×ˢ
        { x : ℝ | x ∈ Icc 0 B ∧ (2 / 5 : ℝ) < x }))) := by
    ext ⟨x1, x2, x3, x4, x5⟩
    simp only [setIB, feasibleSet, mem_ofPred_eq, mem_prod]
    tauto
  rw [hprod, uniformInitLaw_eq, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod]
  have h1 := leafUnif_gt hB_pos (by norm_num : (0 : ℝ) ≤ 4 / 5) (by linarith)
  have h5 := leafUnif_gt hB_pos (by norm_num : (0 : ℝ) ≤ 2 / 5) (by linarith)
  have h3 : midUnif { p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 5 : ℝ) < p.1 ∧ (3 / 5 : ℝ) < p.2 } =
      ENNReal.ofReal (1 / 25 : ℝ) := by
    have hm : MeasurableSet { p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 5 : ℝ) < p.1 ∧ (3 / 5 : ℝ) < p.2 } :=
      measurableSet_simplex2.inter
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd))
    have h := midUnif_between (a := 1 / 5) (b := 3 / 5) (by norm_num) (by norm_num) (by norm_num)
      hm (fun _ hp => hp.1)
      (fun p hp => ⟨⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2.le⟩, hp.1, hp.2.1⟩)
      (fun p hp => ⟨hp.2.1.le, hp.2.2.le, hp.1.2.2⟩)
    rw [show ((1 : ℝ) - 1 / 5 - 3 / 5) ^ 2 = 1 / 25 by norm_num] at h
    exact h
  -- Complement on player 2: `P(p.1 < 4/5) = 1 - P(p.1 ≥ 4/5) = 24/25`
  have h2 : midUnif { p : ℝ × ℝ | p ∈ simplex2 ∧ p.1 < (4 / 5 : ℝ) } =
      ENNReal.ofReal (24 / 25 : ℝ) := by
    set S1 : Set (ℝ × ℝ) := { p : ℝ × ℝ | p ∈ simplex2 ∧ p.1 < (4 / 5 : ℝ) }
    set S2 : Set (ℝ × ℝ) := { p : ℝ × ℝ | p ∈ simplex2 ∧ (4 / 5 : ℝ) ≤ p.1 }
    have hS2_meas : MeasurableSet S2 :=
      measurableSet_simplex2.inter (measurableSet_le measurable_const measurable_fst)
    have hdisj : Disjoint S1 S2 := by
      rw [Set.disjoint_left]; intro p h1' h2'; linarith [h1'.2, h2'.2]
    have hunion : S1 ∪ S2 = simplex2 := by
      ext p; simp only [S1, S2, mem_union, mem_ofPred_eq]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hp; rcases lt_or_ge p.1 (4 / 5 : ℝ) with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
    have hsum : midUnif S1 + midUnif S2 = 1 := by
      rw [← measure_union hdisj hS2_meas, hunion, midUnif_simplex2]
    have hS2_val : midUnif S2 = ENNReal.ofReal (1 / 25 : ℝ) := by
      have h := midUnif_between (a := 4 / 5) (b := 0) (by norm_num) le_rfl (by norm_num)
        hS2_meas (fun _ hp => hp.1)
        (fun p hp => ⟨⟨by linarith [hp.1], hp.2.1.le, hp.2.2.le⟩, hp.1.le⟩)
        (fun p hp => ⟨hp.2, hp.1.2.1, hp.1.2.2⟩)
      rw [show ((1 : ℝ) - 4 / 5 - 0) ^ 2 = 1 / 25 by norm_num] at h
      exact h
    rw [hS2_val] at hsum
    have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal (24 / 25 : ℝ) + ENNReal.ofReal (1 / 25 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [h1eq, add_comm (midUnif S1), add_comm (ENNReal.ofReal (24 / 25 : ℝ))] at hsum
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum
  -- Complement on player 4: `P(p.2 < 2/5) = 1 - P(p.2 ≥ 2/5) = 16/25`
  have h4 : midUnif { p : ℝ × ℝ | p ∈ simplex2 ∧ p.2 < (2 / 5 : ℝ) } =
      ENNReal.ofReal (16 / 25 : ℝ) := by
    set S1 : Set (ℝ × ℝ) := { p : ℝ × ℝ | p ∈ simplex2 ∧ p.2 < (2 / 5 : ℝ) }
    set S2 : Set (ℝ × ℝ) := { p : ℝ × ℝ | p ∈ simplex2 ∧ (2 / 5 : ℝ) ≤ p.2 }
    have hS2_meas : MeasurableSet S2 :=
      measurableSet_simplex2.inter (measurableSet_le measurable_const measurable_snd)
    have hdisj : Disjoint S1 S2 := by
      rw [Set.disjoint_left]; intro p h1' h2'; linarith [h1'.2, h2'.2]
    have hunion : S1 ∪ S2 = simplex2 := by
      ext p; simp only [S1, S2, mem_union, mem_ofPred_eq]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hp; rcases lt_or_ge p.2 (2 / 5 : ℝ) with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
    have hsum : midUnif S1 + midUnif S2 = 1 := by
      rw [← measure_union hdisj hS2_meas, hunion, midUnif_simplex2]
    have hS2_val : midUnif S2 = ENNReal.ofReal (9 / 25 : ℝ) := by
      have h := midUnif_between (a := 0) (b := 2 / 5) le_rfl (by norm_num) (by norm_num)
        hS2_meas (fun _ hp => hp.1)
        (fun p hp => ⟨⟨hp.1.le, by linarith [hp.2.1], hp.2.2.le⟩, hp.2.1.le⟩)
        (fun p hp => ⟨hp.1.1, hp.2, hp.1.2.2⟩)
      rw [show ((1 : ℝ) - 0 - 2 / 5) ^ 2 = 9 / 25 by norm_num] at h
      exact h
    rw [hS2_val] at hsum
    have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal (16 / 25 : ℝ) + ENNReal.ofReal (9 / 25 : ℝ) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [h1eq, add_comm (midUnif S1), add_comm (ENNReal.ofReal (16 / 25 : ℝ))] at hsum
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum
  rw [h1, h2, h3, h4, h5]
  have hn1 : 0 ≤ 1 - 4 / 5 / B := by
    have : 4 / 5 / B ≤ 4 / 5 := div_le_self (by norm_num) hB
    linarith
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hn1]
  congr 1; ring

/-- Exact uniform measure `μ_unif(L) = (1/2500)(1 - 1/(2B))(1 - 4/(5B))`. -/
lemma uniformInitLaw_setL {B : ℝ} (hB : 1 ≤ B) :
    uniformInitLaw B (setL B) =
      ENNReal.ofReal ((1 / 2500 : ℝ) * (1 - 1 / (2 * B)) * (1 - 4 / (5 * B))) := by
  have hB_pos : 0 < B := by linarith
  have : IsProbabilityMeasure (leafUnif B) := isProbabilityMeasure_leafUnif hB_pos
  have : IsProbabilityMeasure midUnif := isProbabilityMeasure_midUnif
  have hprod :
      setL B =
        { x : ℝ | x ∈ Icc 0 B ∧ (4 / 5 : ℝ) < x } ×ˢ
        ({ p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 2 : ℝ) < p.2 } ×ˢ
        ({ p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 5 : ℝ) < p.1 ∧ (3 / 5 : ℝ) < p.2 } ×ˢ
        ({ p : ℝ × ℝ | p ∈ simplex2 ∧ (4 / 5 : ℝ) < p.1 } ×ˢ
        { x : ℝ | x ∈ Icc 0 B ∧ (1 / 2 : ℝ) < x }))) := by
    ext ⟨x1, x2, x3, x4, x5⟩
    simp only [setL, feasibleSet, mem_ofPred_eq, mem_prod]
    tauto
  rw [hprod, uniformInitLaw_eq, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod]
  have h1 := leafUnif_gt hB_pos (by norm_num : (0 : ℝ) ≤ 4 / 5) (by linarith)
  have h5 := leafUnif_gt hB_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith)
  have h2 : midUnif { p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 2 : ℝ) < p.2 } =
      ENNReal.ofReal (1 / 4 : ℝ) := by
    have hm : MeasurableSet { p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 2 : ℝ) < p.2 } :=
      measurableSet_simplex2.inter (measurableSet_lt measurable_const measurable_snd)
    have h := midUnif_between (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num)
      hm (fun _ hp => hp.1)
      (fun p hp => ⟨⟨hp.1.le, by linarith [hp.2.1], hp.2.2.le⟩, hp.2.1⟩)
      (fun p hp => ⟨hp.1.1, hp.2.le, hp.1.2.2⟩)
    rw [show ((1 : ℝ) - 0 - 1 / 2) ^ 2 = 1 / 4 by norm_num] at h
    exact h
  have h3 : midUnif { p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 5 : ℝ) < p.1 ∧ (3 / 5 : ℝ) < p.2 } =
      ENNReal.ofReal (1 / 25 : ℝ) := by
    have hm : MeasurableSet { p : ℝ × ℝ | p ∈ simplex2 ∧ (1 / 5 : ℝ) < p.1 ∧ (3 / 5 : ℝ) < p.2 } :=
      measurableSet_simplex2.inter
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd))
    have h := midUnif_between (a := 1 / 5) (b := 3 / 5) (by norm_num) (by norm_num) (by norm_num)
      hm (fun _ hp => hp.1)
      (fun p hp => ⟨⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2.le⟩, hp.1, hp.2.1⟩)
      (fun p hp => ⟨hp.2.1.le, hp.2.2.le, hp.1.2.2⟩)
    rw [show ((1 : ℝ) - 1 / 5 - 3 / 5) ^ 2 = 1 / 25 by norm_num] at h
    exact h
  have h4 : midUnif { p : ℝ × ℝ | p ∈ simplex2 ∧ (4 / 5 : ℝ) < p.1 } =
      ENNReal.ofReal (1 / 25 : ℝ) := by
    have hm : MeasurableSet { p : ℝ × ℝ | p ∈ simplex2 ∧ (4 / 5 : ℝ) < p.1 } :=
      measurableSet_simplex2.inter (measurableSet_lt measurable_const measurable_fst)
    have h := midUnif_between (a := 4 / 5) (b := 0) (by norm_num) le_rfl (by norm_num)
      hm (fun _ hp => hp.1)
      (fun p hp => ⟨⟨by linarith [hp.1], hp.2.1.le, hp.2.2.le⟩, hp.1⟩)
      (fun p hp => ⟨hp.2.le, hp.1.2.1, hp.1.2.2⟩)
    rw [show ((1 : ℝ) - 4 / 5 - 0) ^ 2 = 1 / 25 by norm_num] at h
    exact h
  rw [h1, h2, h3, h4, h5]
  have hn1 : 0 ≤ 1 - 4 / 5 / B := by
    have : 4 / 5 / B ≤ 4 / 5 := div_le_self (by norm_num) hB
    linarith
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hn1]
  congr 1; ring

end ResourceAllocGame

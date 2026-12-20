/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Specification Sanity Checks for `ResourceAllocGame`

This module imports `Challenge` (never `Defs` or `Solution`) and provides:
1. Eight Hypothesis-Satisfiability Witnesses (`*_nonvacuous`), one for each compared
   theorem `C0`–`C7` in `comparator.json`.
2. Positive and negative definition sanity tests covering every project-local definition
   in `Challenge.lean`.
-/

@[expose] public section

open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set

namespace ResourceAllocGame.Sanity

/-! ### Helper Profiles and Witness Measure -/

def fZero : Profile := (0, (0, 0), (0, 0), (0, 0), 0)

def fLeaf0Off : Profile := (0, (1, 0), (0, 0), (0, 0), 0)

noncomputable def fA : Profile := (4 / 5, (4 / 5, 1 / 5), (1 / 5, 1 / 2), (1 / 2, 1 / 2), 1 / 2)

noncomputable def fIA : Profile :=
  (9 / 10, (1 / 10, 3 / 5), (1 / 5, 1 / 5), (3 / 5, 1 / 10), 3 / 5)

noncomputable def fIB : Profile :=
  (9 / 10, (1 / 10, 1 / 10), (1 / 4, 13 / 20), (1 / 10, 1 / 10), 1 / 2)

noncomputable def fL : Profile :=
  (9 / 10, (1 / 10, 3 / 5), (1 / 4, 13 / 20), (9 / 10, 1 / 20), 3 / 5)

private lemma measurableSet_simplex2 : MeasurableSet simplex2 :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

private lemma measurableSet_feasibleSet_one : MeasurableSet (feasibleSet 1) :=
  measurableSet_Icc.prod
    (measurableSet_simplex2.prod
      (measurableSet_simplex2.prod
        (measurableSet_simplex2.prod measurableSet_Icc)))

noncomputable def leafLaw : Measure ℝ := volume.restrict (Icc 0 1)

noncomputable def midLaw : Measure (ℝ × ℝ) :=
  ((volume.prod volume) simplex2)⁻¹ • (volume.prod volume).restrict simplex2

noncomputable def fullSuppLaw : Measure Profile :=
  leafLaw.prod (midLaw.prod (midLaw.prod (midLaw.prod leafLaw)))

private lemma vol_simplex2_pos : 0 < (volume.prod volume) simplex2 := by
  have hsub : Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2) ⊆ simplex2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; exact ⟨hx.1.le, hy.1.le, by linarith [hx.2, hy.2]⟩
  have hpos : 0 < (volume.prod volume) (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)) := by
    rw [Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact hpos.trans_le (measure_mono hsub)

private lemma vol_simplex2_ne_top : (volume.prod volume) simplex2 ≠ ⊤ := by
  have hsub : simplex2 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩; exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
  have hle : (volume.prod volume) simplex2 ≤ 1 := by
    calc (volume.prod volume) simplex2
        ≤ (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := measure_mono hsub
      _ = 1 := by rw [Measure.prod_prod, Real.volume_Icc]; simp
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

private lemma leafLaw_isProb : IsProbabilityMeasure leafLaw := by
  constructor
  simp [leafLaw, Real.volume_Icc]

private lemma midLaw_isProb : IsProbabilityMeasure midLaw := by
  constructor
  simp only [midLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel vol_simplex2_pos.ne' vol_simplex2_ne_top

private lemma fullSuppLaw_isProb : IsProbabilityMeasure fullSuppLaw := by
  have := leafLaw_isProb
  have := midLaw_isProb
  unfold fullSuppLaw
  infer_instance

private lemma leafLaw_pos_of_open {U : Set ℝ} (hU : IsOpen U) (hne : (U ∩ Icc 0 1).Nonempty) :
    0 < leafLaw (U ∩ Icc 0 1) := by
  rcases hne with ⟨x, hxU, hx0, hx1⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  set t : ℝ := min (1 / 2 : ℝ) (r / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_r : t ≤ r / 2 := min_le_right _ _
  set x' : ℝ := (1 - t) * x + t * (1 / 2)
  have hdist : |x' - x| ≤ r / 2 := by
    have hdiff : x' - x = t * (1 / 2 - x) := by dsimp [x']; ring
    rw [hdiff, abs_mul, abs_of_pos ht_pos]
    have hbx : |1 / 2 - x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 / 2 - x)]
  set δ : ℝ := min (t / 4) (r / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hsub : Ioo (x' - δ) (x' + δ) ⊆ U ∩ Icc 0 1 := by
    intro y hy
    have hδ1 : δ ≤ t / 4 := min_le_left _ _
    have hδ2 : δ ≤ r / 4 := min_le_right _ _
    refine ⟨hball ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      have h1 : |y - x'| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have htri : |y - x| ≤ |y - x'| + |x' - x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (y - x') (x' - x)
      linarith
    · have : 0 ≤ (1 - t) * x := mul_nonneg (by linarith) hx0
      dsimp [x'] at hy; linarith [hy.1]
    · have : (1 - t) * x ≤ 1 - t := by nlinarith
      dsimp [x'] at hy; linarith [hy.2]
  have hpos : 0 < leafLaw (Ioo (x' - δ) (x' + δ)) := by
    simp only [leafLaw, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (hsub.trans inter_subset_right), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact hpos.trans_le (measure_mono hsub)

private lemma midLaw_pos_of_open {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : (U ∩ simplex2).Nonempty) : 0 < midLaw (U ∩ simplex2) := by
  rcases hne with ⟨⟨x, y⟩, hxyU, hx0, hy0, hxy1⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, hyU₂, hUp⟩ := isOpen_prod_iff.mp hU x y hxyU
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hU₁ x hxU₁
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hU₂ y hyU₂
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  set t : ℝ := min (1 / 2 : ℝ) (r / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_r : t ≤ r / 4 := min_le_right _ _
  set x' : ℝ := (1 - t) * x + t * (1 / 3)
  set y' : ℝ := (1 - t) * y + t * (1 / 3)
  set δ : ℝ := min (t / 12) (r / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hsub : Ioo (x' - δ) (x' + δ) ×ˢ Ioo (y' - δ) (y' + δ) ⊆ U ∩ simplex2 := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hδ1 : δ ≤ t / 12 := min_le_left _ _
    have hδ2 : δ ≤ r / 4 := min_le_right _ _
    have hx_le1 : x ≤ 1 := by linarith
    have hy_le1 : y ≤ 1 := by linarith
    refine ⟨hUp ⟨hb₁ ?_, hb₂ ?_⟩, ?_, ?_, ?_⟩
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
  have hm : MeasurableSet (Ioo (x' - δ) (x' + δ) ×ˢ Ioo (y' - δ) (y' + δ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hpos : 0 < midLaw (Ioo (x' - δ) (x' + δ) ×ˢ Ioo (y' - δ) (y' + δ)) := by
    simp only [midLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hm,
      inter_eq_left.mpr (hsub.trans inter_subset_right), Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr vol_simplex2_ne_top)
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        (ENNReal.ofReal_pos.mpr (by linarith)).ne').ne'
  exact hpos.trans_le (measure_mono hsub)

private lemma fullSuppLaw_fullSupport : HasFullSupportOn 1 fullSuppLaw := by
  have := leafLaw_isProb
  have := midLaw_isProb
  have := fullSuppLaw_isProb
  constructor
  · rw [measure_compl measurableSet_feasibleSet_one (measure_ne_top _ _), measure_univ,
      fullSuppLaw, feasibleSet, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod]
    have hl : leafLaw (Icc 0 1) = 1 := by
      simp [leafLaw, Measure.restrict_apply measurableSet_Icc, Real.volume_Icc]
    have hm : midLaw simplex2 = 1 := by
      simp only [midLaw, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_simplex2, inter_self]
      exact ENNReal.inv_mul_cancel vol_simplex2_pos.ne' vol_simplex2_ne_top
    simp [hl, hm]
  · intro U hU ⟨⟨x1, x2, x3, x4, x5⟩, hfU, hx1, hx2, hx3, hx4, hx5⟩
    obtain ⟨U1, V1, hU1, hV1, hx1U, hv1, hs1⟩ := isOpen_prod_iff.mp hU x1 (x2, x3, x4, x5) hfU
    obtain ⟨U2, V2, hU2, hV2, hx2U, hv2, hs2⟩ := isOpen_prod_iff.mp hV1 x2 (x3, x4, x5) hv1
    obtain ⟨U3, V3, hU3, hV3, hx3U, hv3, hs3⟩ := isOpen_prod_iff.mp hV2 x3 (x4, x5) hv2
    obtain ⟨U4, U5, hU4, hU5, hx4U, hx5U, hs4⟩ := isOpen_prod_iff.mp hV3 x4 x5 hv3
    have hbox :
        (U1 ∩ Icc 0 1) ×ˢ ((U2 ∩ simplex2) ×ˢ ((U3 ∩ simplex2) ×ˢ
          ((U4 ∩ simplex2) ×ˢ (U5 ∩ Icc 0 1)))) ⊆ U ∩ feasibleSet 1 := by
      rintro ⟨y1, y2, y3, y4, y5⟩ ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩⟩
      exact ⟨hs1 ⟨a1, hs2 ⟨a2, hs3 ⟨a3, hs4 ⟨a4, a5⟩⟩⟩⟩, ⟨b1, b2, b3, b4, b5⟩⟩
    have hpos :
        0 < fullSuppLaw
          ((U1 ∩ Icc 0 1) ×ˢ ((U2 ∩ simplex2) ×ˢ ((U3 ∩ simplex2) ×ˢ
            ((U4 ∩ simplex2) ×ˢ (U5 ∩ Icc 0 1))))) := by
      rw [fullSuppLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      exact ENNReal.mul_pos (leafLaw_pos_of_open hU1 ⟨x1, hx1U, hx1⟩).ne'
        (ENNReal.mul_pos (midLaw_pos_of_open hU2 ⟨x2, hx2U, hx2⟩).ne'
          (ENNReal.mul_pos (midLaw_pos_of_open hU3 ⟨x3, hx3U, hx3⟩).ne'
            (ENNReal.mul_pos (midLaw_pos_of_open hU4 ⟨x4, hx4U, hx4⟩).ne'
              (leafLaw_pos_of_open hU5 ⟨x5, hx5U, hx5⟩).ne').ne').ne').ne'
    exact hpos.trans_le (measure_mono hbox)

private lemma fZero_feas : fZero ∈ feasibleSet 1 := by
  dsimp [fZero, feasibleSet, simplex2]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩

private lemma fLeaf0Off_feas : fLeaf0Off ∈ feasibleSet 1 := by
  dsimp [fLeaf0Off, feasibleSet, simplex2]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩

private lemma fZero_mem_ne : fZero ∈ nashEquilibria 1 := by
  refine ⟨fZero_feas, fun i => ⟨fZero_feas, fun f' hf' hsame => ?_⟩⟩
  rcases hf' with ⟨⟨h1, _⟩, ⟨h21, h22, _⟩, ⟨h31, h32, _⟩, ⟨h41, h42, _⟩, ⟨h5, _⟩⟩
  fin_cases i
  · simp only [SameOtherPlayers] at hsame
    simp [playerUtil, realizedProfile, fZero, util, hsame, min_eq_right h1]
  · rcases hsame with ⟨ha, hb⟩
    simp [playerUtil, realizedProfile, fZero, util, ha, hb, min_eq_left h21, min_eq_right h22]
  · rcases hsame with ⟨ha, hb, hc⟩
    simp [playerUtil, realizedProfile, fZero, util, ha, hb, hc, min_eq_left h31, min_eq_right h32]
  · rcases hsame with ⟨ha, hb, hc, hd⟩
    simp [playerUtil, realizedProfile, fZero, util, ha, hb, hc, hd, min_eq_left h41, min_eq_right h42]
  · rcases hsame with ⟨ha, hb, hc, hd⟩
    simp [playerUtil, realizedProfile, fZero, util, ha, hb, hc, hd, min_eq_left h5]

private lemma fLeaf0Off_nonBR : nonBRPlayers 1 fLeaf0Off = ({0} : Finset (Fin 5)) := by
  ext i
  simp only [nonBRPlayers, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i
  · refine iff_of_true ?_ (by decide)
    intro ⟨_, hbr⟩
    let f' : Profile := (1, (1, 0), (0, 0), (0, 0), 0)
    have hf' : f' ∈ feasibleSet 1 := by
      dsimp [f', feasibleSet, simplex2]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num⟩⟩
    have hle := hbr f' hf' rfl
    norm_num [playerUtil, realizedProfile, f', fLeaf0Off, util] at hle
  · refine iff_of_false (not_not.mpr ?_) (by decide)
    refine ⟨fLeaf0Off_feas, fun f' hf' hsame => ?_⟩
    rcases hf' with ⟨_, ⟨h21, h22, _⟩, _, _, _⟩
    rcases hsame with ⟨ha, hb⟩
    simp [playerUtil, realizedProfile, fLeaf0Off, util, ha, hb, min_eq_left h21, min_eq_right h22]
  · refine iff_of_false (not_not.mpr ?_) (by decide)
    refine ⟨fLeaf0Off_feas, fun f' hf' hsame => ?_⟩
    rcases hf' with ⟨_, _, ⟨h31, h32, _⟩, _, _⟩
    rcases hsame with ⟨ha, hb, hc⟩
    simp [playerUtil, realizedProfile, fLeaf0Off, util, ha, hb, hc, min_eq_left h31, min_eq_right h32]
  · refine iff_of_false (not_not.mpr ?_) (by decide)
    refine ⟨fLeaf0Off_feas, fun f' hf' hsame => ?_⟩
    rcases hf' with ⟨_, _, _, ⟨h41, h42, _⟩, _⟩
    rcases hsame with ⟨ha, hb, hc, hd⟩
    simp [playerUtil, realizedProfile, fLeaf0Off, util, ha, hb, hc, hd, min_eq_left h41, min_eq_right h42]
  · refine iff_of_false (not_not.mpr ?_) (by decide)
    refine ⟨fLeaf0Off_feas, fun f' hf' hsame => ?_⟩
    rcases hf' with ⟨_, _, _, _, ⟨h5, _⟩⟩
    rcases hsame with ⟨ha, hb, hc, hd⟩
    simp [playerUtil, realizedProfile, fLeaf0Off, util, ha, hb, hc, hd, min_eq_left h5]

/-! ### Part 1: Hypothesis-Satisfiability Witnesses (All 8 Compared Theorems) -/

theorem game_wellPosed_and_bestResponse_char_nonvacuous :
    ∃ (B : ℝ) (_ : 1 ≤ B), True :=
  ⟨1, le_rfl, trivial⟩

theorem nashEquilibria_isPathConnected_nonvacuous :
    ∃ (B : ℝ) (_ : 1 ≤ B), True :=
  ⟨1, le_rfl, trivial⟩

theorem two_equilibria_distinct_welfare_nonvacuous :
    ∃ (B : ℝ) (_ : 1 ≤ B), True :=
  ⟨2, by norm_num, trivial⟩

theorem p1_reaches_both_equilibria_nonvacuous :
    ∃ (B : ℝ) (_ : 1 ≤ B) (μ : Measure Profile) (_ : IsProbabilityMeasure μ), True :=
  ⟨1, le_rfl, Measure.dirac fZero, inferInstance, trivial⟩

theorem p1_uniform_explicit_bounds_nonvacuous :
    ∃ (B : ℝ) (_ : 1 ≤ B), True :=
  ⟨1, le_rfl, trivial⟩

theorem p2_absorption_bounds_nonvacuous :
    ∃ (B : ℝ) (_ : 1 ≤ B) (μ : Measure Profile) (_ : IsProbabilityMeasure μ), True :=
  ⟨1, le_rfl, Measure.dirac fZero, inferInstance, trivial⟩

theorem limitWelfare_not_unimodal_and_two_peaks_nonvacuous :
    ∃ (B : ℝ) (_ : 1 ≤ B) (μ : Measure Profile)
      (_ : IsProbabilityMeasure μ) (_ : HasFullSupportOn B μ), True :=
  ⟨1, le_rfl, fullSuppLaw, fullSuppLaw_isProb, fullSuppLaw_fullSupport, trivial⟩

theorem p1_exact_law_on_L_nonvacuous :
    ∃ (B : ℝ) (_ : 1 ≤ B), True :=
  ⟨1, le_rfl, trivial⟩

/-! ### Part 2: Positive and Negative Definition Sanity Tests -/

theorem sanity_util_pos : util 0 = 0 ∧ util (1 / 2) = 7 / 8 ∧ util 2 = 5 / 2 := by
  norm_num [util]

theorem sanity_util_neg : util 1 ≠ 2 := by
  norm_num [util]

theorem sanity_simplex2_pos : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ simplex2 := by
  norm_num [simplex2]

theorem sanity_simplex2_neg : ((1 : ℝ), (1 : ℝ)) ∉ simplex2 := by
  norm_num [simplex2]

theorem sanity_feasibleSet_pos : fZero ∈ feasibleSet 1 := fZero_feas

theorem sanity_feasibleSet_neg :
    ((2 : ℝ), (0, 0), (0, 0), (0, 0), 0) ∉ feasibleSet 1 := by
  intro h; norm_num [feasibleSet] at h

theorem sanity_realizedProfile_profileA_pos : realizedProfile fA = profileA := by
  norm_num [realizedProfile, fA, profileA]

theorem sanity_realizedProfile_neg : realizedProfile fZero ≠ profileA := by
  intro h
  have := congr_arg Prod.fst h
  norm_num [realizedProfile, fZero, profileA] at this

theorem sanity_profileB_pos : profileB.2.2.1 = 3 / 5 := by
  norm_num [profileB]

theorem sanity_profileA_ne_profileB : profileA ≠ profileB := by
  intro h
  have := congr_arg (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1) h
  norm_num [profileA, profileB] at this

theorem sanity_playerUtil_pos : playerUtil 0 fZero = 0 := by
  norm_num [playerUtil, realizedProfile, fZero, util]

theorem sanity_playerUtil_neg : playerUtil 0 fA ≠ 0 := by
  norm_num [playerUtil, realizedProfile, fA, util]

theorem sanity_socialWelfare_pos : socialWelfare fZero = 0 := by
  simp [socialWelfare, Fin.sum_univ_succ, playerUtil, realizedProfile, fZero, util]

theorem sanity_socialWelfare_neg : socialWelfare fA ≠ 0 := by
  unfold socialWelfare
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, playerUtil, realizedProfile, fA, util]
  norm_num

theorem sanity_sameOtherPlayers_pos :
    SameOtherPlayers 0 fZero (1, (0, 0), (0, 0), (0, 0), 0) := rfl

theorem sanity_sameOtherPlayers_neg : ¬ SameOtherPlayers 0 fZero fLeaf0Off := by
  intro h
  have := congr_arg (fun q => q.1.1) h
  norm_num [fZero, fLeaf0Off] at this

theorem sanity_cappedByNeighbors_pos : CappedByNeighbors 0 fZero fZero := le_rfl

theorem sanity_cappedByNeighbors_neg :
    ¬ CappedByNeighbors 0 fZero (1, (0, 0), (0, 0), (0, 0), 0) := by
  norm_num [CappedByNeighbors, fZero]

theorem sanity_clampPlayer_pos : clampPlayer 0 fZero = fZero := by
  simp [clampPlayer, fZero]

theorem sanity_clampPlayer_neg :
    clampPlayer 0 (1, (0, 0), (0, 0), (0, 0), 0) ≠ (1, (0, 0), (0, 0), (0, 0), 0) := by
  intro h
  have := congr_arg Prod.fst h
  norm_num [clampPlayer] at this

theorem sanity_isBestResponse_pos : IsBestResponse 1 0 fZero :=
  fZero_mem_ne.2 0

theorem sanity_isBestResponse_neg : ¬ IsBestResponse 1 0 fLeaf0Off := by
  have hm : (0 : Fin 5) ∈ nonBRPlayers 1 fLeaf0Off := by rw [fLeaf0Off_nonBR]; simp
  simpa [nonBRPlayers] using hm

theorem sanity_nashEquilibria_pos : fZero ∈ nashEquilibria 1 :=
  fZero_mem_ne

theorem sanity_nashEquilibria_neg : fLeaf0Off ∉ nashEquilibria 1 :=
  fun h => sanity_isBestResponse_neg (h.2 0)

theorem sanity_pessimisticMove_pos : pessimisticMove 0 fZero = fZero := rfl

theorem sanity_pessimisticMove_neg : pessimisticMove 0 fLeaf0Off ≠ fLeaf0Off := by
  intro h
  have := congr_arg Prod.fst h
  norm_num [pessimisticMove, fLeaf0Off] at this

theorem sanity_nonBRPlayers_pos : nonBRPlayers 1 fZero = ∅ := by
  ext i; simp [nonBRPlayers, fZero_mem_ne.2 i]

theorem sanity_nonBRPlayers_neg : nonBRPlayers 1 fLeaf0Off ≠ ∅ := by
  rw [fLeaf0Off_nonBR]; simp

theorem sanity_pickFromNonempty_pos :
    pickFromNonempty ({0} : Finset (Fin 5)) 0 = some 0 := by
  unfold pickFromNonempty
  rw [dite_eq_left (show 0 < ({0} : Finset (Fin 5)).card by simp)]
  congr 1
  have hmem : ({0} : Finset (Fin 5)).orderEmbOfFin rfl
      ⟨(0 : Fin 60).val % ({0} : Finset (Fin 5)).card,
        Nat.mod_lt _ (show 0 < ({0} : Finset (Fin 5)).card by simp)⟩ ∈
      Set.range (({0} : Finset (Fin 5)).orderEmbOfFin rfl) := ⟨_, rfl⟩
  rw [Finset.range_orderEmbOfFin, Finset.coe_singleton, mem_singleton_iff] at hmem
  exact hmem

theorem sanity_pickFromNonempty_neg :
    pickFromNonempty (∅ : Finset (Fin 5)) 0 ≠ some 0 := by
  simp [pickFromNonempty]

theorem sanity_p1Step_pos : p1Step 1 fZero 0 = fZero := by
  simp [p1Step, sanity_nonBRPlayers_pos, pickFromNonempty]

theorem sanity_p1Step_neg : p1Step 1 fLeaf0Off 0 ≠ fLeaf0Off := by
  rw [p1Step, fLeaf0Off_nonBR, sanity_pickFromNonempty_pos]
  exact sanity_pessimisticMove_neg

theorem sanity_p1Trajectory_pos : p1Trajectory 1 fZero (fun _ => 0) 0 = fZero := rfl

theorem sanity_p1Trajectory_neg : p1Trajectory 1 fLeaf0Off (fun _ => 0) 1 ≠ fLeaf0Off :=
  sanity_p1Step_neg

theorem sanity_p2Trajectory_pos : p2Trajectory fZero (fun _ => 0) 0 = fZero := rfl

theorem sanity_p2Trajectory_neg : p2Trajectory fLeaf0Off (fun _ => 0) 1 ≠ fLeaf0Off :=
  sanity_pessimisticMove_neg

theorem sanity_p1CoinMeasure_pos : p1CoinMeasure univ = 1 := by
  have hp60 : IsProbabilityMeasure ((60 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 60))) := by
    constructor
    simp only [Measure.smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
      Finset.card_univ, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have : IsProbabilityMeasure p1CoinMeasure := by unfold p1CoinMeasure; infer_instance
  exact measure_univ

theorem sanity_p1CoinMeasure_neg : p1CoinMeasure ∅ ≠ 1 := by
  simp

theorem sanity_p2CoinMeasure_pos : p2CoinMeasure univ = 1 := by
  have hp5 : IsProbabilityMeasure ((5 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 5))) := by
    constructor
    simp only [Measure.smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
      Finset.card_univ, Fintype.card_fin]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have : IsProbabilityMeasure p2CoinMeasure := by unfold p2CoinMeasure; infer_instance
  exact measure_univ

theorem sanity_p2CoinMeasure_neg : p2CoinMeasure ∅ ≠ 1 := by
  simp

theorem sanity_setIA_pos : fIA ∈ setIA 1 := by
  dsimp [setIA, feasibleSet, simplex2, fIA]; norm_num

theorem sanity_setIA_neg : fZero ∉ setIA 1 := by
  intro h; norm_num [setIA, fZero] at h

theorem sanity_setIB_pos : fIB ∈ setIB 1 := by
  dsimp [setIB, feasibleSet, simplex2, fIB]; norm_num

theorem sanity_setIB_neg : fZero ∉ setIB 1 := by
  intro h; norm_num [setIB, fZero] at h

theorem sanity_setL_pos : fL ∈ setL 1 := by
  dsimp [setL, feasibleSet, simplex2, fL]; norm_num

theorem sanity_setL_neg : fZero ∉ setL 1 := by
  intro h; norm_num [setL, fZero] at h

theorem sanity_hasFullSupportOn_pos : HasFullSupportOn 1 fullSuppLaw :=
  fullSuppLaw_fullSupport

theorem sanity_hasFullSupportOn_neg : ¬ HasFullSupportOn 1 (Measure.dirac fZero) := by
  intro h
  let U : Set Profile := { f : Profile | (1 / 2 : ℝ) < f.1 }
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hne : (U ∩ feasibleSet 1).Nonempty := ⟨fA, by dsimp [U, fA]; norm_num,
    by dsimp [feasibleSet, simplex2, fA]; norm_num⟩
  have hpos := h.2 U hU hne
  have hm : MeasurableSet (U ∩ feasibleSet 1) := hU.measurableSet.inter measurableSet_feasibleSet_one
  rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem] at hpos
  · exact lt_irrefl 0 hpos
  · intro hf0; norm_num [U, fZero] at hf0

theorem sanity_uniformInitLaw_pos : uniformInitLaw 1 ∅ = 0 :=
  measure_empty

theorem sanity_uniformInitLaw_neg :
    uniformInitLaw 1
      (Ioo 0 1 ×ˢ ((Ioo 0 (1 / 2) ×ˢ Ioo 0 (1 / 2)) ×ˢ
        ((Ioo 0 (1 / 2) ×ˢ Ioo 0 (1 / 2)) ×ˢ
          ((Ioo 0 (1 / 2) ×ˢ Ioo 0 (1 / 2)) ×ˢ Ioo 0 1)))) ≠ 0 := by
  refine ne_of_gt ?_
  unfold uniformInitLaw
  dsimp only
  have hsq_sub : Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2) ⊆ simplex2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; exact ⟨hx.1.le, hy.1.le, by linarith [hx.2, hy.2]⟩
  have hl : (0 : ℝ≥0∞) < ((ENNReal.ofReal 1)⁻¹ • volume.restrict (Icc (0 : ℝ) 1)) (Ioo 0 1) := by
    simp [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Icc_self,
      Real.volume_Ioo]
  have hm_set : MeasurableSet (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hm : (0 : ℝ≥0∞) <
      ((ENNReal.ofReal (1 / 2 : ℝ))⁻¹ • (volume.prod volume).restrict simplex2)
        (Ioo 0 (1 / 2) ×ˢ Ioo 0 (1 / 2)) := by
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hm_set,
      inter_eq_left.mpr hsq_sub, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne').ne'
  have : IsFiniteMeasure ((ENNReal.ofReal 1)⁻¹ • volume.restrict (Icc (0 : ℝ) 1)) := by
    constructor
    simp [Real.volume_Icc]
  have : IsFiniteMeasure ((ENNReal.ofReal (1 / 2 : ℝ))⁻¹ • (volume.prod volume).restrict simplex2) := by
    constructor
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by norm_num)))
      vol_simplex2_ne_top.lt_top
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  exact ENNReal.mul_pos hl.ne'
    (ENNReal.mul_pos hm.ne' (ENNReal.mul_pos hm.ne' (ENNReal.mul_pos hm.ne' hl.ne').ne').ne').ne'

theorem sanity_isUnimodal_pos : IsUnimodal (Measure.dirac (0 : ℝ)) := by
  refine ⟨0, ⟨convex_Iio 0, fun x hx y hy a b ha hb hab => ?_⟩,
    ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩⟩
  · have hxy : a * x + b * y < 0 := by
      have := convex_Iio (0 : ℝ) hx hy ha hb hab
      simpa [smul_eq_mul] using this
    simp [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem,
      not_le.mpr hx, not_le.mpr hy, not_le.mpr hxy]
  · have hxy : 0 < a * x + b * y := by
      have := convex_Ioi (0 : ℝ) hx hy ha hb hab
      simpa [smul_eq_mul] using this
    simp only [smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic, mem_Iic,
      hx.le, hy.le, hxy.le, indicator_of_mem, Pi.one_apply, ENNReal.toReal_one, mul_one]
    linarith

theorem sanity_isUnimodal_neg :
    ¬ IsUnimodal (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)) := by
  rintro ⟨m, hcvx, hccv⟩
  rcases le_or_gt m (0 : ℝ) with hm | hm
  · have h := hccv.2 (mem_Ioi.mpr (by linarith : m < (1 / 2 : ℝ)))
      (mem_Ioi.mpr (by linarith : m < (1 : ℝ)))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, Measure.add_apply, Measure.dirac_apply' _ measurableSet_Iic] at h
    have h1 : (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * 1 = 3 / 4 := by norm_num
    rw [h1] at h
    simp only [Set.indicator_of_mem (mem_Iic.mpr (by norm_num : (0 : ℝ) ≤ 3 / 4)),
      Set.indicator_of_notMem (mem_Iic.not.mpr (by norm_num : ¬ (1 : ℝ) ≤ 3 / 4)),
      Set.indicator_of_mem (mem_Iic.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)),
      Set.indicator_of_notMem (mem_Iic.not.mpr (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)),
      Set.indicator_of_mem (mem_Iic.mpr (by norm_num : (0 : ℝ) ≤ 1)),
      Set.indicator_of_mem (mem_Iic.mpr (by norm_num : (1 : ℝ) ≤ 1)),
      Pi.one_apply, add_zero, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top,
      ENNReal.toReal_one] at h
    norm_num at h
  · set δ : ℝ := min (m / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_m : δ < m := (min_le_left _ _).trans_lt (by linarith)
    have hδ_1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have h := hcvx.2 (mem_Iio.mpr (by linarith : -δ < m))
      (mem_Iio.mpr (by linarith : δ < m))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, Measure.add_apply, Measure.dirac_apply' _ measurableSet_Iic] at h
    have h0 : (1 / 2 : ℝ) * (-δ) + (1 / 2) * δ = 0 := by ring
    rw [h0] at h
    simp only [Set.indicator_of_mem (mem_Iic.mpr (le_rfl : (0 : ℝ) ≤ 0)),
      Set.indicator_of_notMem (mem_Iic.not.mpr (by norm_num : ¬ (1 : ℝ) ≤ 0)),
      Set.indicator_of_notMem (mem_Iic.not.mpr (by linarith : ¬ (0 : ℝ) ≤ -δ)),
      Set.indicator_of_notMem (mem_Iic.not.mpr (by linarith : ¬ (1 : ℝ) ≤ -δ)),
      Set.indicator_of_mem (mem_Iic.mpr (by linarith : (0 : ℝ) ≤ δ)),
      Set.indicator_of_notMem (mem_Iic.not.mpr (by linarith : ¬ (1 : ℝ) ≤ δ)),
      Pi.one_apply, add_zero, ENNReal.toReal_zero, ENNReal.toReal_one] at h
    norm_num at h

theorem sanity_isIntervalPartition_pos :
    IsIntervalPartition (Set.range (fun n : ℤ => Ico (n : ℝ) ((n : ℝ) + 1))) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans hz.1, hz.2.trans_lt hy.2⟩⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hm hn
    have hmn : m ≠ n := fun h => hne (by rw [h])
    have h1 : m ≤ n - 1 ∨ n ≤ m - 1 := by omega
    rcases h1 with hle | hle
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
      linarith [hm.2, hn.1]
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ m)
      linarith [hn.2, hm.1]
  · ext x; simp only [mem_sUnion, mem_range, mem_univ, iff_true]
    refine ⟨Ico (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1), ⟨⌊x⌋, rfl⟩, Int.floor_le x, Int.lt_floor_add_one x⟩
  · rintro _ ⟨n, rfl⟩ x hx y hy
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem sanity_isIntervalPartition_neg :
    ¬ IsIntervalPartition ({univ} : Set (Set ℝ)) 1 := by
  intro ⟨_, _, _, hdiam⟩
  have h := hdiam univ (mem_singleton univ) 0 (mem_univ 0) 2 (mem_univ 2)
  norm_num at h

end ResourceAllocGame.Sanity

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ResourceAllocGame.Defs
public import ResourceAllocGame.UniformMeasure
public import ResourceAllocGame.BestResponse
public import ResourceAllocGame.Equilibria
public import ResourceAllocGame.Dynamics
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure of Khinchin Unimodality and Two-Peak Histograms (Claim C6)

Proves:
- Lemma 3 (`no_atom_of_unimodal_ne`): a Khinchin-unimodal probability measure on `ℝ` has no
  atom at any `x ≠ m`, hence at most one atom.
- Countability of atoms of any probability measure on `ℝ`, yielding an atom-free point `c ∈ (a, b)`.
- Separated two-peak histograms (`two_peaks_of_two_atoms`) for every sequence of interval
  partitions with mesh `δ_n → 0`.
- Claim C6 (`limitWelfare_not_unimodal_and_two_peaks`) for both Protocols P1 and P2.
-/

@[expose] public section

open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set Filter

namespace ResourceAllocGame

private lemma tendsto_sub_one_div_add_one (x : ℝ) :
    Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, show x - 1 / ((n : ℝ) + 1) - x = -(1 / ((n : ℝ) + 1)) by ring,
    abs_neg, abs_of_pos (by positivity)]
  have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hle
  linarith

/-- Lemma 3: a Khinchin-unimodal probability measure `ν` on `ℝ` has no atom at any `x ≠ m`. -/
lemma no_atom_of_unimodal_ne {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {m x : ℝ}
    (hcvx : ConvexOn ℝ (Iio m) (fun y : ℝ => (ν (Iic y)).toReal))
    (hccv : ConcaveOn ℝ (Ioi m) (fun y : ℝ => (ν (Iic y)).toReal))
    (hx : x ≠ m) : ν {x} = 0 := by
  let F : ℝ → ℝ := fun y => (ν (Iic y)).toReal
  have hcont : ContinuousAt F x := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hcon : ContinuousOn F (Iio m) := by
        rw [← isOpen_Iio.interior_eq]; exact hcvx.continuousOn_interior
      exact hcon.continuousAt (Iio_mem_nhds hlt)
    · have hcon : ContinuousOn F (Ioi m) := by
        rw [← isOpen_Ioi.interior_eq]; exact hccv.continuousOn_interior
      exact hcon.continuousAt (Ioi_mem_nhds hgt)
  have hlim : Tendsto (fun n : ℕ => F (x - 1 / ((n : ℝ) + 1)) + (ν {x}).toReal)
      atTop (𝓝 (F x + (ν {x}).toReal)) :=
    (hcont.tendsto.comp (tendsto_sub_one_div_add_one x)).add tendsto_const_nhds
  have hle : ∀ n : ℕ, F (x - 1 / ((n : ℝ) + 1)) + (ν {x}).toReal ≤ F x := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hdisj : Disjoint (Iic (x - 1 / ((n : ℝ) + 1))) {x} :=
      Set.disjoint_singleton_right.mpr (by simp only [mem_Iic, not_le]; linarith)
    have hsub : Iic (x - 1 / ((n : ℝ) + 1)) ∪ {x} ⊆ Iic x := by
      rintro y (hy | rfl)
      · exact (mem_Iic.mp hy).trans (by linarith)
      · exact le_rfl
    have hmeas_le : ν (Iic (x - 1 / ((n : ℝ) + 1))) + ν {x} ≤ ν (Iic x) := by
      rw [← measure_union hdisj (measurableSet_singleton x)]
      exact measure_mono hsub
    have htoReal := (ENNReal.toReal_le_toReal
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ν _⟩)
      (measure_ne_top ν _)).mpr hmeas_le
    rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at htoReal
    exact htoReal
  have hbound : F x + (ν {x}).toReal ≤ F x := le_of_tendsto' hlim hle
  have hzero_real : (ν {x}).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff (ν {x})).mp hzero_real |>.resolve_right (measure_ne_top ν _)

/-- A probability measure on `ℝ` with two distinct atoms is not Khinchin-unimodal. -/
lemma not_unimodal_of_two_atoms {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a b : ℝ} (hab : a ≠ b) (ha : 0 < ν {a}) (hb : 0 < ν {b}) : ¬ IsUnimodal ν := by
  rintro ⟨m, hcvx, hccv⟩
  by_cases ham : a = m
  · have hbm : b ≠ m := fun h => hab (ham.trans h.symm)
    exact hb.ne' (no_atom_of_unimodal_ne hcvx hccv hbm)
  · exact ha.ne' (no_atom_of_unimodal_ne hcvx hccv ham)

/-- Any probability measure on `ℝ` has at most countably many atoms. -/
lemma countable_atoms_of_isProbabilityMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    { x : ℝ | ν {x} ≠ 0 }.Countable := by
  let S (k : ℕ) : Set ℝ := { x : ℝ | ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ ν {x} }
  have hfin : ∀ k : ℕ, (S k).Finite := by
    intro k
    by_contra hinf
    have hinf' : (S k).Infinite := hinf
    obtain ⟨T, hTsub, hTcard⟩ := hinf'.exists_subset_card_eq (k + 2)
    have hdisj : Set.PairwiseDisjoint (↑T : Set ℝ) (fun x : ℝ => ({x} : Set ℝ)) := by
      intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy
    have hsum_le : ∑ x ∈ T, ν {x} ≤ 1 := by
      calc ∑ x ∈ T, ν {x}
          = ν (⋃ x ∈ T, ({x} : Set ℝ)) :=
            (measure_biUnion_finset hdisj (fun x _ => measurableSet_singleton x)).symm
        _ ≤ ν univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have hsum_ge : ENNReal.ofReal (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ ∑ x ∈ T, ν {x} := by
      calc ENNReal.ofReal (((k : ℝ) + 2) / ((k : ℝ) + 1))
          = ((k + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
            rw [← ENNReal.ofReal_natCast (k + 2), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; ring
        _ = ∑ _x ∈ T, ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hTcard]
        _ ≤ ∑ x ∈ T, ν {x} := Finset.sum_le_sum fun x hx => hTsub (Finset.mem_coe.mpr hx)
    have hgt1 : (1 : ℝ≥0∞) < ENNReal.ofReal (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
      rw [← ENNReal.ofReal_one]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [one_lt_div hkpos]
      linarith
    exact not_lt_of_ge (hsum_ge.trans hsum_le) hgt1
  have hsub : { x : ℝ | ν {x} ≠ 0 } ⊆ ⋃ k : ℕ, S k := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    have hpos : 0 < (ν {x}).toReal := ENNReal.toReal_pos hx (measure_ne_top ν _)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    refine mem_iUnion.mpr ⟨k, ?_⟩
    calc ENNReal.ofReal (1 / ((k : ℝ) + 1))
        ≤ ENNReal.ofReal (ν {x}).toReal := ENNReal.ofReal_le_ofReal hk.le
      _ = ν {x} := ENNReal.ofReal_toReal (measure_ne_top ν _)
  exact (Set.countable_iUnion fun k => (hfin k).countable).mono hsub

/-- Between any `a < b`, a probability measure on `ℝ` has an atom-free point `c ∈ (a, b)`. -/
lemma exists_zero_atom_in_Ioo {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a b : ℝ} (hab : a < b) : ∃ c ∈ Ioo a b, ν {c} = 0 := by
  by_contra hall
  push Not at hall
  have hsub : Ioo a b ⊆ { x : ℝ | ν {x} ≠ 0 } := fun c hc => hall c hc
  have hvol0 : volume (Ioo a b) = 0 :=
    le_antisymm
      ((measure_mono hsub).trans_eq ((countable_atoms_of_isProbabilityMeasure ν).measure_zero volume))
      zero_le
  rw [Real.volume_Ioo] at hvol0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol0

/-- Separated two-peak histograms for any probability measure with two distinct atoms `a < b`. -/
lemma two_peaks_of_two_atoms {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a b : ℝ} (hab : a < b) (ha : 0 < ν {a}) (hb : 0 < ν {b})
    (P : ℕ → Set (Set ℝ)) (δ : ℕ → ℝ)
    (hP : ∀ n, IsIntervalPartition (P n) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ C₁ ∈ P n, ∃ C₂ ∈ P n, ∃ C₃ ∈ P n,
      (∀ x ∈ C₁, ∀ y ∈ C₂, x < y) ∧ (∀ x ∈ C₂, ∀ y ∈ C₃, x < y) ∧
      ν C₂ < min (ν C₁) (ν C₃) := by
  obtain ⟨c, ⟨hac, hcb⟩, hc0⟩ := exists_zero_atom_in_Ioo (ν := ν) hab
  set η : ℝ≥0∞ := min (ν {a}) (ν {b})
  have hη_pos : 0 < η := lt_min ha hb
  -- Shrinking closed intervals around `c` have measure tending to `ν {c} = 0`
  let J (m : ℕ) : Set ℝ := Icc (c - 1 / ((m : ℝ) + 1)) (c + 1 / ((m : ℝ) + 1))
  have hJ_meas : ∀ m : ℕ, NullMeasurableSet (J m) ν := fun _ => measurableSet_Icc.nullMeasurableSet
  have hJ_anti : Antitone J := by
    intro m₁ m₂ hm x hx
    have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hJ_inter : (⋂ m : ℕ, J m) = {c} := by
    ext y
    simp only [mem_iInter, J, mem_Icc, mem_singleton_iff]
    constructor
    · intro hy
      by_contra hne
      have hpos : 0 < |y - c| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      specialize hy m
      have habs : |y - c| ≤ 1 / ((m : ℝ) + 1) := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      linarith
    · rintro rfl m
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  have hlim_J : Tendsto (fun m : ℕ => ν (J m)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hJ_meas hJ_anti ⟨0, measure_ne_top ν _⟩
    rw [hJ_inter, hc0] at h
    exact h
  have hev_J : ∀ᶠ m in atTop, ν (J m) < η := hlim_J.eventually (Iio_mem_nhds hη_pos)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev_J
  have hJM_lt : ν (J M) < η := hM M le_rfl
  -- Choose `ε > 0` smaller than `c - a`, `b - c`, and `1 / (M + 1)`
  set ε : ℝ := min (min (c - a) (b - c)) (1 / ((M : ℝ) + 1))
  have hε_pos : 0 < ε := lt_min (lt_min (sub_pos.mpr hac) (sub_pos.mpr hcb)) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hδ) ε hε_pos
  refine ⟨N, fun n hn => ?_⟩
  have hδ_lt : |δ n| < ε := by
    simpa [Real.dist_eq, sub_zero] using hN n hn
  have hδ_ca : δ n < c - a :=
    (le_abs_self (δ n)).trans_lt (hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_bc : δ n < b - c :=
    (le_abs_self (δ n)).trans_lt (hδ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_M : δ n ≤ 1 / ((M : ℝ) + 1) :=
    (le_abs_self (δ n)).trans (hδ_lt.le.trans (min_le_right _ _))
  obtain ⟨hord, hdisj, hunion, hdiam⟩ := hP n
  have ha_u : a ∈ ⋃₀ P n := hunion.symm ▸ mem_univ a
  have hc_u : c ∈ ⋃₀ P n := hunion.symm ▸ mem_univ c
  have hb_u : b ∈ ⋃₀ P n := hunion.symm ▸ mem_univ b
  obtain ⟨C₁, hC₁, haC₁⟩ := mem_sUnion.mp ha_u
  obtain ⟨C₂, hC₂, hcC₂⟩ := mem_sUnion.mp hc_u
  obtain ⟨C₃, hC₃, hbC₃⟩ := mem_sUnion.mp hb_u
  have hne12 : C₁ ≠ C₂ := by
    rintro rfl
    have hle := hdiam C₁ hC₁ c hcC₂ a haC₁
    rw [abs_of_pos (sub_pos.mpr hac)] at hle
    linarith
  have hne23 : C₂ ≠ C₃ := by
    rintro rfl
    have hle := hdiam C₂ hC₂ b hbC₃ c hcC₂
    rw [abs_of_pos (sub_pos.mpr hcb)] at hle
    linarith
  have h12 : ∀ x ∈ C₁, ∀ y ∈ C₂, x < y := by
    intro x hx y hy
    by_contra hnot
    push Not at hnot
    have hdisj12 : Disjoint C₁ C₂ := hdisj hC₁ hC₂ hne12
    have hxy_ne : x ≠ y := fun heq => Set.disjoint_left.mp hdisj12 hx (heq ▸ hy)
    have hyx : y < x := lt_of_le_of_ne hnot hxy_ne.symm
    rcases le_or_gt c x with hcx | hxc
    · have hc_in1 : c ∈ C₁ := (hord C₁ hC₁).out haC₁ hx ⟨hac.le, hcx⟩
      exact Set.disjoint_left.mp hdisj12 hc_in1 hcC₂
    · have hx_in2 : x ∈ C₂ := (hord C₂ hC₂).out hy hcC₂ ⟨hyx.le, hxc.le⟩
      exact Set.disjoint_left.mp hdisj12 hx hx_in2
  have h23 : ∀ x ∈ C₂, ∀ y ∈ C₃, x < y := by
    intro x hx y hy
    by_contra hnot
    push Not at hnot
    have hdisj23 : Disjoint C₂ C₃ := hdisj hC₂ hC₃ hne23
    have hxy_ne : x ≠ y := fun heq => Set.disjoint_left.mp hdisj23 hx (heq ▸ hy)
    have hyx : y < x := lt_of_le_of_ne hnot hxy_ne.symm
    rcases le_or_gt b x with hbx | hxb
    · have hb_in2 : b ∈ C₂ := (hord C₂ hC₂).out hcC₂ hx ⟨hcb.le, hbx⟩
      exact Set.disjoint_left.mp hdisj23 hb_in2 hbC₃
    · have hx_in3 : x ∈ C₃ := (hord C₃ hC₃).out hy hbC₃ ⟨hyx.le, hxb.le⟩
      exact Set.disjoint_left.mp hdisj23 hx hx_in3
  have hC2_sub : C₂ ⊆ J M := by
    intro x hx
    have hle := (hdiam C₂ hC₂ x hx c hcC₂).trans hδ_M
    have habs := abs_le.mp hle
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hpeak : ν C₂ < min (ν C₁) (ν C₃) := by
    calc ν C₂
        ≤ ν (J M) := measure_mono hC2_sub
      _ < min (ν {a}) (ν {b}) := hJM_lt
      _ ≤ min (ν C₁) (ν C₃) :=
        min_le_min (measure_mono (singleton_subset_iff.mpr haC₁))
          (measure_mono (singleton_subset_iff.mpr hbC₃))
  exact ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, h12, h23, hpeak⟩

/-- Claim C6 (Failure of Khinchin unimodality & separated two-peak histograms):
under either P1 or P2 with any full-support initial law `μ`, any random variable `W` agreeing
with `W_∞` wherever the limit exists has atoms at `9/2` and `1831/400`, fails Khinchin
unimodality, and exhibits two separated peaks in every sufficiently fine interval partition. -/
theorem limitWelfare_not_unimodal_and_two_peaks (B : ℝ) (hB : 1 ≤ B)
    (μ : Measure Profile) [IsProbabilityMeasure μ] (hsupp : HasFullSupportOn B μ) :
    (∀ (W : Profile × (ℕ → Fin 60) → ℝ),
      AEMeasurable W (μ.prod p1CoinMeasure) →
      (∀ p w, Tendsto (fun t => socialWelfare (p1Trajectory B p.1 p.2 t)) atTop (𝓝 w) → W p = w) →
      let ν := (μ.prod p1CoinMeasure).map W
      0 < ν {9 / 2} ∧ 0 < ν {1831 / 400} ∧ ¬ IsUnimodal ν ∧
      ∀ (P : ℕ → Set (Set ℝ)) (δ : ℕ → ℝ),
        (∀ n, IsIntervalPartition (P n) (δ n)) →
        Tendsto δ atTop (𝓝 0) →
        ∃ N : ℕ, ∀ n ≥ N, ∃ C₁ ∈ P n, ∃ C₂ ∈ P n, ∃ C₃ ∈ P n,
          (∀ x ∈ C₁, ∀ y ∈ C₂, x < y) ∧ (∀ x ∈ C₂, ∀ y ∈ C₃, x < y) ∧
          ν C₂ < min (ν C₁) (ν C₃)) ∧
    (∀ (W : Profile × (ℕ → Fin 5) → ℝ),
      AEMeasurable W (μ.prod p2CoinMeasure) →
      (∀ p w, Tendsto (fun t => socialWelfare (p2Trajectory p.1 p.2 t)) atTop (𝓝 w) → W p = w) →
      let ν := (μ.prod p2CoinMeasure).map W
      0 < ν {9 / 2} ∧ 0 < ν {1831 / 400} ∧ ¬ IsUnimodal ν ∧
      ∀ (P : ℕ → Set (Set ℝ)) (δ : ℕ → ℝ),
        (∀ n, IsIntervalPartition (P n) (δ n)) →
        Tendsto δ atTop (𝓝 0) →
        ∃ N : ℕ, ∀ n ≥ N, ∃ C₁ ∈ P n, ∃ C₂ ∈ P n, ∃ C₃ ∈ P n,
          (∀ x ∈ C₁, ∀ y ∈ C₂, x < y) ∧ (∀ x ∈ C₂, ∀ y ∈ C₃, x < y) ∧
          ν C₂ < min (ν C₁) (ν C₃)) := by
  have : IsProbabilityMeasure p1CoinMeasure := isProbabilityMeasure_p1CoinMeasure
  have : IsProbabilityMeasure p2CoinMeasure := isProbabilityMeasure_p2CoinMeasure
  have hlt : (9 / 2 : ℝ) < (1831 / 400 : ℝ) := by norm_num
  constructor
  · -- Protocol P1
    intro W hW_meas hW_lim
    set ν := (μ.prod p1CoinMeasure).map W
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hW_meas).mpr inferInstance
    obtain ⟨hC3A, hC3B, hC3pos⟩ := p1_reaches_both_equilibria B hB μ
    obtain ⟨hposA, hposB⟩ := hC3pos hsupp
    have hsubA :
        { p : Profile × (ℕ → Fin 60) |
          ∃ t : ℕ, nonBRPlayers B (p1Trajectory B p.1 p.2 t) = ∅ ∧
            realizedProfile (p1Trajectory B p.1 p.2 t) = profileA } ⊆ W ⁻¹' {1831 / 400} := by
      rintro ⟨f₀, ω⟩ ⟨t₀, hstop, hreal⟩
      simp only [mem_preimage, mem_singleton_iff]
      apply hW_lim (f₀, ω) (1831 / 400)
      rw [← socialWelfare_of_profileA hreal]
      exact tendsto_socialWelfare_of_p1_stop hstop
    have hsubB :
        { p : Profile × (ℕ → Fin 60) |
          ∃ t : ℕ, nonBRPlayers B (p1Trajectory B p.1 p.2 t) = ∅ ∧
            realizedProfile (p1Trajectory B p.1 p.2 t) = profileB } ⊆ W ⁻¹' {9 / 2} := by
      rintro ⟨f₀, ω⟩ ⟨t₀, hstop, hreal⟩
      simp only [mem_preimage, mem_singleton_iff]
      apply hW_lim (f₀, ω) (9 / 2)
      rw [← socialWelfare_of_profileB hreal]
      exact tendsto_socialWelfare_of_p1_stop hstop
    have hatomA : 0 < ν {1831 / 400} := by
      rw [Measure.map_apply_of_aemeasurable hW_meas (measurableSet_singleton _)]
      exact hposA.trans_le (hC3A.trans (measure_mono hsubA))
    have hatomB : 0 < ν {9 / 2} := by
      rw [Measure.map_apply_of_aemeasurable hW_meas (measurableSet_singleton _)]
      exact hposB.trans_le (hC3B.trans (measure_mono hsubB))
    refine ⟨hatomB, hatomA, not_unimodal_of_two_atoms hlt.ne hatomB hatomA, ?_⟩
    intro P δ hP hδ
    exact two_peaks_of_two_atoms hlt hatomB hatomA P δ hP hδ
  · -- Protocol P2
    intro W hW_meas hW_lim
    set ν := (μ.prod p2CoinMeasure).map W
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hW_meas).mpr inferInstance
    obtain ⟨hC5A, hC5B⟩ := p2_absorption_bounds B hB μ
    have hposA : 0 < ENNReal.ofReal (2 / 125 : ℝ) * μ (setIA B) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (setIA_pos_of_fullSupport hB hsupp).ne'
    have hposB : 0 < ENNReal.ofReal (2 / 25 : ℝ) * μ (setIB B) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (setIB_pos_of_fullSupport hB hsupp).ne'
    have hsubA :
        { p : Profile × (ℕ → Fin 5) |
          ∀ t : ℕ, 3 ≤ t → realizedProfile (p2Trajectory p.1 p.2 t) = profileA } ⊆
        W ⁻¹' {1831 / 400} := by
      rintro ⟨f₀, σ⟩ hA
      simp only [mem_preimage, mem_singleton_iff]
      apply hW_lim (f₀, σ) (1831 / 400)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with t ht
      exact (socialWelfare_of_profileA (hA t ht)).symm
    have hsubB :
        { p : Profile × (ℕ → Fin 5) |
          ∀ t : ℕ, 2 ≤ t → realizedProfile (p2Trajectory p.1 p.2 t) = profileB } ⊆
        W ⁻¹' {9 / 2} := by
      rintro ⟨f₀, σ⟩ hB'
      simp only [mem_preimage, mem_singleton_iff]
      apply hW_lim (f₀, σ) (9 / 2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with t ht
      exact (socialWelfare_of_profileB (hB' t ht)).symm
    have hatomA : 0 < ν {1831 / 400} := by
      rw [Measure.map_apply_of_aemeasurable hW_meas (measurableSet_singleton _)]
      exact hposA.trans_le (hC5A.trans (measure_mono hsubA))
    have hatomB : 0 < ν {9 / 2} := by
      rw [Measure.map_apply_of_aemeasurable hW_meas (measurableSet_singleton _)]
      exact hposB.trans_le (hC5B.trans (measure_mono hsubB))
    refine ⟨hatomB, hatomA, not_unimodal_of_two_atoms hlt.ne hatomB hatomA, ?_⟩
    intro P δ hP hδ
    exact two_peaks_of_two_atoms hlt hatomB hatomA P δ hP hδ

end ResourceAllocGame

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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Best-Response Dynamics under Protocols P1 and P2 (Claims C3, C4, C5, C7)

Proves:
- Exact finite-step cylinder measure formulas on `p1CoinMeasure` and `p2CoinMeasure`.
- Evaluation lemmas for `pessimisticMove` and `IsBestResponse` across all 5 players.
- Claim C3 (`p1_reaches_both_equilibria`): lower bounds `μ(I_A)/4` and `μ(I_B)/3` for P1.
- Claim C4 (`p1_uniform_explicit_bounds`): uniform-initialization explicit bounds for all `B ≥ 1`
  and `B = 1`.
- Claim C5 (`p2_absorption_bounds`): absorbing sets `S_A`, `S_B` and lower bounds
  `(2/125) μ(I_A)` and `(2/25) μ(I_B)` for P2.
- Claim C7 (`p1_exact_law_on_L`): complete 9-leaf P1 decision tree on `L` with exact
  terminal distribution `{A: 3/8, B*: 5/8}` in at most 4 moves.
-/

@[expose] public section

open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set Filter

namespace ResourceAllocGame

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (i : Fin 5) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-! ### Part 1: General P1 Stopping and Cylinder-Measure Helpers -/

lemma mem_nonBRPlayers {B : ℝ} {f : Profile} {i : Fin 5} :
    i ∈ nonBRPlayers B f ↔ ¬ IsBestResponse B i f := by
  simp [nonBRPlayers]

lemma nonBRPlayers_eq_of_iff {B : ℝ} {f : Profile} {S : Finset (Fin 5)}
    (h : ∀ i : Fin 5, ¬ IsBestResponse B i f ↔ i ∈ S) :
    nonBRPlayers B f = S := by
  ext i; simp [mem_nonBRPlayers, h i]

lemma nonBRPlayers_eq_empty_of_all {B : ℝ} {f : Profile}
    (h : ∀ i : Fin 5, IsBestResponse B i f) :
    nonBRPlayers B f = ∅ := by
  ext i; simp [mem_nonBRPlayers, h i]

lemma p1Step_of_empty {B : ℝ} {f : Profile} (h : nonBRPlayers B f = ∅) (k : Fin 60) :
    p1Step B f k = f := by
  unfold p1Step pickFromNonempty
  rw [h]
  simp

lemma p1Trajectory_eq_of_empty_le {B : ℝ} {f₀ : Profile} {ω : ℕ → Fin 60} {t₀ t : ℕ}
    (h : nonBRPlayers B (p1Trajectory B f₀ ω t₀) = ∅) (ht : t₀ ≤ t) :
    p1Trajectory B f₀ ω t = p1Trajectory B f₀ ω t₀ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, p1Trajectory, ih, p1Step_of_empty h]

lemma tendsto_socialWelfare_of_p1_stop {B : ℝ} {f₀ : Profile} {ω : ℕ → Fin 60} {t₀ : ℕ}
    (h : nonBRPlayers B (p1Trajectory B f₀ ω t₀) = ∅) :
    Tendsto (fun t => socialWelfare (p1Trajectory B f₀ ω t)) atTop
      (𝓝 (socialWelfare (p1Trajectory B f₀ ω t₀))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
  rw [p1Trajectory_eq_of_empty_le h ht]

lemma pickFromNonempty_mem {S : Finset (Fin 5)} (hS : S.Nonempty) (k : Fin 60) :
    ∃ i ∈ S, pickFromNonempty S k = some i := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  refine ⟨S.orderEmbOfFin rfl ⟨k.val % S.card, Nat.mod_lt _ hpos⟩, ?_, ?_⟩
  · have hr := Finset.range_orderEmbOfFin S (rfl : S.card = S.card)
    have hmem : S.orderEmbOfFin rfl ⟨k.val % S.card, Nat.mod_lt _ hpos⟩ ∈
        Set.range (S.orderEmbOfFin rfl) := ⟨_, rfl⟩
    rwa [hr, Finset.mem_coe] at hmem
  · unfold pickFromNonempty; rw [dite_eq_left hpos]

lemma pickFromNonempty_singleton (i : Fin 5) (k : Fin 60) :
    pickFromNonempty ({i} : Finset (Fin 5)) k = some i := by
  obtain ⟨j, hj, hpick⟩ := pickFromNonempty_mem (Finset.singleton_nonempty i) k
  rw [Finset.mem_singleton] at hj
  rwa [hj] at hpick

lemma inv_nat_eq_ofReal {n : ℕ} (hn : 0 < n) :
    (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (n : ℝ)) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast]

private lemma inv_two_eq_ofReal : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
  have h := inv_nat_eq_ofReal (show 0 < 2 by norm_num)
  simp only [Nat.cast_ofNat] at h
  exact h

private lemma inv_three_eq_ofReal : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3 : ℝ) := by
  have h := inv_nat_eq_ofReal (show 0 < 3 by norm_num)
  simp only [Nat.cast_ofNat] at h
  exact h

private lemma inv_five_eq_ofReal : (5 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 5 : ℝ) := by
  have h := inv_nat_eq_ofReal (show 0 < 5 by norm_num)
  simp only [Nat.cast_ofNat] at h
  exact h

lemma measurableSet_p1_coord (t : ℕ) (P : Fin 60 → Prop) :
    MeasurableSet { ω : ℕ → Fin 60 | P (ω t) } :=
  (measurable_pi_apply t) (MeasurableSet.of_discrete (s := { k : Fin 60 | P k }))

lemma measurableSet_p2_coord (t : ℕ) (P : Fin 5 → Prop) :
    MeasurableSet { σ : ℕ → Fin 5 | P (σ t) } :=
  (measurable_pi_apply t) (MeasurableSet.of_discrete (s := { k : Fin 5 | P k }))

private lemma measurableSet_p1_cyl2 (P0 P1 : Fin 60 → Prop) :
    MeasurableSet { ω : ℕ → Fin 60 | P0 (ω 0) ∧ P1 (ω 1) } :=
  (measurableSet_p1_coord 0 P0).inter (measurableSet_p1_coord 1 P1)

private lemma measurableSet_p1_cyl3 (P0 P1 P2 : Fin 60 → Prop) :
    MeasurableSet { ω : ℕ → Fin 60 | P0 (ω 0) ∧ P1 (ω 1) ∧ P2 (ω 2) } :=
  (measurableSet_p1_coord 0 P0).inter
    ((measurableSet_p1_coord 1 P1).inter (measurableSet_p1_coord 2 P2))

private lemma measurableSet_p1_cyl4 (P0 P1 P2 P3 : Fin 60 → Prop) :
    MeasurableSet { ω : ℕ → Fin 60 | P0 (ω 0) ∧ P1 (ω 1) ∧ P2 (ω 2) ∧ P3 (ω 3) } :=
  (measurableSet_p1_coord 0 P0).inter
    ((measurableSet_p1_coord 1 P1).inter
      ((measurableSet_p1_coord 2 P2).inter (measurableSet_p1_coord 3 P3)))

private lemma measurableSet_p2_cyl2 (P0 P1 : Fin 5 → Prop) :
    MeasurableSet { σ : ℕ → Fin 5 | P0 (σ 0) ∧ P1 (σ 1) } :=
  (measurableSet_p2_coord 0 P0).inter (measurableSet_p2_coord 1 P1)

private lemma measurableSet_p2_cyl3 (P0 P1 P2 : Fin 5 → Prop) :
    MeasurableSet { σ : ℕ → Fin 5 | P0 (σ 0) ∧ P1 (σ 1) ∧ P2 (σ 2) } :=
  (measurableSet_p2_coord 0 P0).inter
    ((measurableSet_p2_coord 1 P1).inter (measurableSet_p2_coord 2 P2))

lemma p1CoinMeasure_cyl2 {S₀ S₁ : Finset (Fin 5)} {i₀ i₁ : Fin 5}
    (h0 : i₀ ∈ S₀) (h1 : i₁ ∈ S₁) :
    p1CoinMeasure { ω : ℕ → Fin 60 |
      pickFromNonempty S₀ (ω 0) = some i₀ ∧
      pickFromNonempty S₁ (ω 1) = some i₁ } =
      (S₀.card : ℝ≥0∞)⁻¹ * (S₁.card : ℝ≥0∞)⁻¹ := by
  let f : ℕ → Set (Fin 60)
    | 0 => { k | pickFromNonempty S₀ k = some i₀ }
    | 1 => { k | pickFromNonempty S₁ k = some i₁ }
    | _ => univ
  have heq : { ω : ℕ → Fin 60 |
      pickFromNonempty S₀ (ω 0) = some i₀ ∧
      pickFromNonempty S₁ (ω 1) = some i₁ } = Set.pi ({0, 1} : Finset ℕ) f := by
    ext ω; simp [f]
  rw [heq, p1CoinMeasure,
    Measure.infinitePi_pi
      (μ := fun _ : ℕ => ((60 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 60))))
      (hμ := fun _ => isProbabilityMeasure_unifFin60)
      (s := ({0, 1} : Finset ℕ)) (t := f) (fun _ _ => MeasurableSet.of_discrete)]
  simp only [Finset.prod_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by decide),
    Finset.prod_singleton, f, pickFromNonempty_measure S₀ i₀ h0,
    pickFromNonempty_measure S₁ i₁ h1]

lemma p1CoinMeasure_cyl3 {S₀ S₁ S₂ : Finset (Fin 5)} {i₀ i₁ i₂ : Fin 5}
    (h0 : i₀ ∈ S₀) (h1 : i₁ ∈ S₁) (h2 : i₂ ∈ S₂) :
    p1CoinMeasure { ω : ℕ → Fin 60 |
      pickFromNonempty S₀ (ω 0) = some i₀ ∧
      pickFromNonempty S₁ (ω 1) = some i₁ ∧
      pickFromNonempty S₂ (ω 2) = some i₂ } =
      (S₀.card : ℝ≥0∞)⁻¹ * (S₁.card : ℝ≥0∞)⁻¹ * (S₂.card : ℝ≥0∞)⁻¹ := by
  let f : ℕ → Set (Fin 60)
    | 0 => { k | pickFromNonempty S₀ k = some i₀ }
    | 1 => { k | pickFromNonempty S₁ k = some i₁ }
    | 2 => { k | pickFromNonempty S₂ k = some i₂ }
    | _ => univ
  have heq : { ω : ℕ → Fin 60 |
      pickFromNonempty S₀ (ω 0) = some i₀ ∧
      pickFromNonempty S₁ (ω 1) = some i₁ ∧
      pickFromNonempty S₂ (ω 2) = some i₂ } = Set.pi ({0, 1, 2} : Finset ℕ) f := by
    ext ω; simp [f]
  rw [heq, p1CoinMeasure,
    Measure.infinitePi_pi
      (μ := fun _ : ℕ => ((60 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 60))))
      (hμ := fun _ => isProbabilityMeasure_unifFin60)
      (s := ({0, 1, 2} : Finset ℕ)) (t := f) (fun _ _ => MeasurableSet.of_discrete)]
  simp only [Finset.prod_insert (show (0 : ℕ) ∉ ({1, 2} : Finset ℕ) by decide),
    Finset.prod_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide),
    Finset.prod_singleton, f, pickFromNonempty_measure S₀ i₀ h0,
    pickFromNonempty_measure S₁ i₁ h1, pickFromNonempty_measure S₂ i₂ h2, mul_assoc]

lemma p1CoinMeasure_cyl4 {S₀ S₁ S₂ S₃ : Finset (Fin 5)} {i₀ i₁ i₂ i₃ : Fin 5}
    (h0 : i₀ ∈ S₀) (h1 : i₁ ∈ S₁) (h2 : i₂ ∈ S₂) (h3 : i₃ ∈ S₃) :
    p1CoinMeasure { ω : ℕ → Fin 60 |
      pickFromNonempty S₀ (ω 0) = some i₀ ∧
      pickFromNonempty S₁ (ω 1) = some i₁ ∧
      pickFromNonempty S₂ (ω 2) = some i₂ ∧
      pickFromNonempty S₃ (ω 3) = some i₃ } =
      (S₀.card : ℝ≥0∞)⁻¹ * (S₁.card : ℝ≥0∞)⁻¹ * (S₂.card : ℝ≥0∞)⁻¹ * (S₃.card : ℝ≥0∞)⁻¹ := by
  let f : ℕ → Set (Fin 60)
    | 0 => { k | pickFromNonempty S₀ k = some i₀ }
    | 1 => { k | pickFromNonempty S₁ k = some i₁ }
    | 2 => { k | pickFromNonempty S₂ k = some i₂ }
    | 3 => { k | pickFromNonempty S₃ k = some i₃ }
    | _ => univ
  have heq : { ω : ℕ → Fin 60 |
      pickFromNonempty S₀ (ω 0) = some i₀ ∧
      pickFromNonempty S₁ (ω 1) = some i₁ ∧
      pickFromNonempty S₂ (ω 2) = some i₂ ∧
      pickFromNonempty S₃ (ω 3) = some i₃ } = Set.pi ({0, 1, 2, 3} : Finset ℕ) f := by
    ext ω; simp [f]
  rw [heq, p1CoinMeasure,
    Measure.infinitePi_pi
      (μ := fun _ : ℕ => ((60 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 60))))
      (hμ := fun _ => isProbabilityMeasure_unifFin60)
      (s := ({0, 1, 2, 3} : Finset ℕ)) (t := f) (fun _ _ => MeasurableSet.of_discrete)]
  simp only [Finset.prod_insert (show (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ) by decide),
    Finset.prod_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
    Finset.prod_insert (show (2 : ℕ) ∉ ({3} : Finset ℕ) by decide),
    Finset.prod_singleton, f, pickFromNonempty_measure S₀ i₀ h0,
    pickFromNonempty_measure S₁ i₁ h1, pickFromNonempty_measure S₂ i₂ h2,
    pickFromNonempty_measure S₃ i₃ h3, mul_assoc]

lemma p2CoinMeasure_cyl2 (a b : Fin 5) :
    p2CoinMeasure { σ : ℕ → Fin 5 | σ 0 = a ∧ σ 1 = b } = ENNReal.ofReal (1 / 25 : ℝ) := by
  let f : ℕ → Set (Fin 5)
    | 0 => {a}
    | 1 => {b}
    | _ => univ
  have heq : { σ : ℕ → Fin 5 | σ 0 = a ∧ σ 1 = b } = Set.pi ({0, 1} : Finset ℕ) f := by
    ext σ; simp [f]
  rw [heq, p2CoinMeasure,
    Measure.infinitePi_pi
      (μ := fun _ : ℕ => ((5 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 5))))
      (hμ := fun _ => isProbabilityMeasure_unifFin5)
      (s := ({0, 1} : Finset ℕ)) (t := f) (fun _ _ => MeasurableSet.of_discrete)]
  simp only [Finset.prod_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by decide),
    Finset.prod_singleton, f, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  rw [inv_five_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; norm_num

lemma p2CoinMeasure_cyl3 (a b c : Fin 5) :
    p2CoinMeasure { σ : ℕ → Fin 5 | σ 0 = a ∧ σ 1 = b ∧ σ 2 = c } = ENNReal.ofReal (1 / 125 : ℝ) := by
  let f : ℕ → Set (Fin 5)
    | 0 => {a}
    | 1 => {b}
    | 2 => {c}
    | _ => univ
  have heq : { σ : ℕ → Fin 5 | σ 0 = a ∧ σ 1 = b ∧ σ 2 = c } = Set.pi ({0, 1, 2} : Finset ℕ) f := by
    ext σ; simp [f]
  rw [heq, p2CoinMeasure,
    Measure.infinitePi_pi
      (μ := fun _ : ℕ => ((5 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 5))))
      (hμ := fun _ => isProbabilityMeasure_unifFin5)
      (s := ({0, 1, 2} : Finset ℕ)) (t := f) (fun _ _ => MeasurableSet.of_discrete)]
  simp only [Finset.prod_insert (show (0 : ℕ) ∉ ({1, 2} : Finset ℕ) by decide),
    Finset.prod_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide),
    Finset.prod_singleton, f, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  rw [inv_five_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; norm_num

/-! ### Part 2: Continuity, Measurability of `nonBRPlayers` Level Sets, and Evaluation Table -/

lemma continuous_clampPlayer (i : Fin 5) : Continuous (clampPlayer i) := by
  have c1 : Continuous (fun f : Profile => f.1) := continuous_fst
  have c21 : Continuous (fun f : Profile => f.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have c22 : Continuous (fun f : Profile => f.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have c31 : Continuous (fun f : Profile => f.2.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have c32 : Continuous (fun f : Profile => f.2.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have c41 : Continuous (fun f : Profile => f.2.2.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have c42 : Continuous (fun f : Profile => f.2.2.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have c5 : Continuous (fun f : Profile => f.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  induction i using fin5_cases
  · exact (c1.min c21).prodMk continuous_snd
  · exact c1.prodMk (((c21.min c1).prodMk (c22.min c31)).prodMk (continuous_snd.comp continuous_snd))
  · exact c1.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (((c31.min c22).prodMk (c32.min c41)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  · exact c1.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (((c41.min c32).prodMk (c42.min c5)).prodMk c5)))
  · exact c1.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).prodMk
          (c5.min c42))))

lemma continuous_pessimisticMove (i : Fin 5) : Continuous (pessimisticMove i) := by
  have c1 : Continuous (fun f : Profile => f.1) := continuous_fst
  have c21 : Continuous (fun f : Profile => f.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have c22 : Continuous (fun f : Profile => f.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have c31 : Continuous (fun f : Profile => f.2.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have c32 : Continuous (fun f : Profile => f.2.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have c41 : Continuous (fun f : Profile => f.2.2.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have c42 : Continuous (fun f : Profile => f.2.2.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have c5 : Continuous (fun f : Profile => f.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  induction i using fin5_cases
  · exact c21.prodMk continuous_snd
  · exact c1.prodMk
      (((c1.min (continuous_const.max (continuous_const.sub c31))).prodMk
        (c31.min (continuous_const.max (continuous_const.sub c1)))).prodMk
        (continuous_snd.comp continuous_snd))
  · exact c1.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (((c22.min (continuous_const.max (continuous_const.sub c41))).prodMk
        (c41.min (continuous_const.max (continuous_const.sub c22)))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  · exact c1.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (((c32.min (continuous_const.max (continuous_const.sub c5))).prodMk
          (c5.min (continuous_const.max (continuous_const.sub c32)))).prodMk c5)))
  · exact c1.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).prodMk c42)))

lemma measurableSet_nonBRPlayers_comp_eq {B : ℝ} (hB : 1 ≤ B) {g : Profile → Profile}
    (hg_cont : Continuous g) (hg_feas : ∀ f ∈ feasibleSet B, g f ∈ feasibleSet B)
    (S : Finset (Fin 5)) :
    MeasurableSet { f ∈ feasibleSet B | nonBRPlayers B (g f) = S } := by
  have heq :
      { f ∈ feasibleSet B | nonBRPlayers B (g f) = S } =
        feasibleSet B ∩
          ⋂ i : Fin 5,
            if i ∈ S then { f : Profile | clampPlayer i (g f) ≠ pessimisticMove i (g f) }
            else { f : Profile | clampPlayer i (g f) = pessimisticMove i (g f) } := by
    ext f
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hf, hS⟩
      refine ⟨hf, fun i => ?_⟩
      have hbr := isBestResponse_iff_clamp_eq_pessimistic hB (hg_feas f hf) i
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]; simp only [mem_ofPred_eq]
        rw [← hS, mem_nonBRPlayers, hbr] at hi
        exact hi
      · rw [ite_eq_right hi]; simp only [mem_ofPred_eq]
        rw [← hS, mem_nonBRPlayers, hbr, not_not] at hi
        exact hi
    · rintro ⟨hf, hi⟩
      refine ⟨hf, ?_⟩
      ext i
      rw [mem_nonBRPlayers, isBestResponse_iff_clamp_eq_pessimistic hB (hg_feas f hf) i]
      specialize hi i
      by_cases hmem : i ∈ S
      · rw [ite_eq_left hmem] at hi; exact iff_of_true hi hmem
      · rw [ite_eq_right hmem] at hi; simp only [mem_ofPred_eq] at hi; exact iff_of_false (not_not.mpr hi) hmem
  rw [heq]
  refine (measurableSet_feasibleSet B).inter (MeasurableSet.iInter fun i => ?_)
  have hcl : MeasurableSet { f : Profile | clampPlayer i (g f) = pessimisticMove i (g f) } :=
    (isClosed_eq ((continuous_clampPlayer i).comp hg_cont)
      ((continuous_pessimisticMove i).comp hg_cont)).measurableSet
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]; exact hcl.compl
  · rw [ite_eq_right hi]; exact hcl

lemma measurableSet_setIA (B : ℝ) : MeasurableSet (setIA B) := by
  have c1 : Measurable (fun f : Profile => f.1) := measurable_fst
  have c22 : Measurable (fun f : Profile => f.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have c31 : Measurable (fun f : Profile => f.2.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have c32 : Measurable (fun f : Profile => f.2.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have c41 : Measurable (fun f : Profile => f.2.2.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have c5 : Measurable (fun f : Profile => f.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact (measurableSet_feasibleSet B).inter
    ((measurableSet_lt measurable_const c22).inter
      ((measurableSet_lt measurable_const c41).inter
        ((measurableSet_lt (c31.add c32) measurable_const).inter
          ((measurableSet_lt measurable_const c5).inter (measurableSet_lt measurable_const c1)))))

lemma measurableSet_setIB (B : ℝ) : MeasurableSet (setIB B) := by
  have c1 : Measurable (fun f : Profile => f.1) := measurable_fst
  have c21 : Measurable (fun f : Profile => f.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have c31 : Measurable (fun f : Profile => f.2.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have c32 : Measurable (fun f : Profile => f.2.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have c42 : Measurable (fun f : Profile => f.2.2.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have c5 : Measurable (fun f : Profile => f.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact (measurableSet_feasibleSet B).inter
    ((measurableSet_lt measurable_const c31).inter
      ((measurableSet_lt measurable_const c32).inter
        ((measurableSet_lt c21 measurable_const).inter
          ((measurableSet_lt measurable_const c1).inter
            ((measurableSet_lt c42 measurable_const).inter (measurableSet_lt measurable_const c5))))))

/-! ### Evaluation Table for `pessimisticMove` and `IsBestResponse` -/

lemma isBestResponse_0_iff {B : ℝ} (hB : 1 ≤ B) {f : Profile} (hf : f ∈ feasibleSet B) :
    IsBestResponse B 0 f ↔ f.2.1.1 ≤ f.1 := by
  rw [isBestResponse_iff_clamp_eq_pessimistic hB hf 0]
  rcases f with ⟨f1, ⟨f21, f22⟩, f3, f4, f5⟩
  simp only [clampPlayer, pessimisticMove, Prod.mk.injEq, and_true, min_eq_right_iff]

lemma isBestResponse_4_iff {B : ℝ} (hB : 1 ≤ B) {f : Profile} (hf : f ∈ feasibleSet B) :
    IsBestResponse B 4 f ↔ f.2.2.2.1.2 ≤ f.2.2.2.2 := by
  rw [isBestResponse_iff_clamp_eq_pessimistic hB hf 4]
  rcases f with ⟨f1, f2, f3, ⟨f41, f42⟩, f5⟩
  simp only [clampPlayer, pessimisticMove, Prod.mk.injEq, true_and, min_eq_right_iff]

lemma pessimisticMove_1_E2 {f : Profile} (h1 : (4 / 5 : ℝ) ≤ f.1) (h31 : (1 / 5 : ℝ) ≤ f.2.2.1.1) :
    pessimisticMove 1 f = (f.1, (4 / 5, 1 / 5), f.2.2) := by
  simp only [pessimisticMove, Prod.mk.injEq, true_and, and_true]
  exact ⟨by rw [max_eq_left (by linarith), min_eq_right h1],
    by rw [max_eq_left (by linarith), min_eq_right h31]⟩

lemma pessimisticMove_2_E3a {f : Profile} (h22 : (1 / 2 : ℝ) ≤ f.2.1.2)
    (h41 : (1 / 2 : ℝ) ≤ f.2.2.2.1.1) :
    pessimisticMove 2 f = (f.1, f.2.1, (1 / 2, 1 / 2), f.2.2.2) := by
  simp only [pessimisticMove, Prod.mk.injEq, true_and, and_true]
  exact ⟨by rw [max_eq_left (by linarith), min_eq_right h22],
    by rw [max_eq_left (by linarith), min_eq_right h41]⟩

lemma pessimisticMove_2_E3b {f : Profile} (h22 : f.2.1.2 = 1 / 5)
    (h41 : (1 / 2 : ℝ) ≤ f.2.2.2.1.1) :
    pessimisticMove 2 f = (f.1, f.2.1, (1 / 5, min f.2.2.2.1.1 (4 / 5)), f.2.2.2) := by
  simp only [pessimisticMove, Prod.mk.injEq, true_and, and_true, h22]
  exact ⟨by rw [max_eq_left (by linarith), min_eq_left (by norm_num)],
    by rw [max_eq_right (by norm_num)]; norm_num⟩

lemma pessimisticMove_3_E4a {f : Profile} (h32 : (3 / 5 : ℝ) ≤ f.2.2.1.2)
    (h5 : (2 / 5 : ℝ) ≤ f.2.2.2.2) :
    pessimisticMove 3 f = (f.1, f.2.1, f.2.2.1, (3 / 5, 2 / 5), f.2.2.2.2) := by
  simp only [pessimisticMove, Prod.mk.injEq, true_and, and_true]
  exact ⟨by rw [max_eq_left (by linarith), min_eq_right h32],
    by rw [max_eq_left (by linarith), min_eq_right h5]⟩

lemma pessimisticMove_3_E4b {f : Profile} (h32 : f.2.2.1.2 = 1 / 2)
    (h5 : (1 / 2 : ℝ) ≤ f.2.2.2.2) :
    pessimisticMove 3 f = (f.1, f.2.1, f.2.2.1, (1 / 2, 1 / 2), f.2.2.2.2) := by
  simp only [pessimisticMove, Prod.mk.injEq, true_and, and_true, h32]
  exact ⟨by rw [max_eq_left (by linarith), min_eq_left (by norm_num)],
    by rw [max_eq_right (by norm_num), min_eq_right (by linarith)]; norm_num⟩

private lemma pm1 {f₁₂ f₅₄ : ℝ} {f₂ f₃ f₄ : ℝ × ℝ}
    (h1 : (4 / 5 : ℝ) ≤ f₁₂) (h31 : (1 / 5 : ℝ) ≤ f₃.1) :
    pessimisticMove 1 (f₁₂, f₂, f₃, f₄, f₅₄) = (f₁₂, (4 / 5, 1 / 5), f₃, f₄, f₅₄) :=
  pessimisticMove_1_E2 (f := (f₁₂, f₂, f₃, f₄, f₅₄)) h1 h31

private lemma pm1_half {f₁₂ f₅₄ : ℝ} {f₂ f₄ : ℝ × ℝ}
    (h1 : (4 / 5 : ℝ) ≤ f₁₂) :
    pessimisticMove 1 (f₁₂, f₂, (1 / 2, 1 / 2), f₄, f₅₄) =
      (f₁₂, (4 / 5, 1 / 5), (1 / 2, 1 / 2), f₄, f₅₄) :=
  pessimisticMove_1_E2 (f := (f₁₂, f₂, (1 / 2, 1 / 2), f₄, f₅₄)) h1 (by norm_num)

private lemma pm2a {f₁₂ f₅₄ : ℝ} {f₂ f₃ f₄ : ℝ × ℝ}
    (h22 : (1 / 2 : ℝ) ≤ f₂.2) (h41 : (1 / 2 : ℝ) ≤ f₄.1) :
    pessimisticMove 2 (f₁₂, f₂, f₃, f₄, f₅₄) = (f₁₂, f₂, (1 / 2, 1 / 2), f₄, f₅₄) :=
  pessimisticMove_2_E3a (f := (f₁₂, f₂, f₃, f₄, f₅₄)) h22 h41

private lemma pm2a_half {f₁₂ f₅₄ : ℝ} {f₂ f₃ : ℝ × ℝ}
    (h22 : (1 / 2 : ℝ) ≤ f₂.2) :
    pessimisticMove 2 (f₁₂, f₂, f₃, (1 / 2, 1 / 2), f₅₄) =
      (f₁₂, f₂, (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₅₄) :=
  pessimisticMove_2_E3a (f := (f₁₂, f₂, f₃, (1 / 2, 1 / 2), f₅₄)) h22 le_rfl

private lemma pm2a_35 {f₁₂ f₅₄ : ℝ} {f₂ f₃ : ℝ × ℝ}
    (h22 : (1 / 2 : ℝ) ≤ f₂.2) :
    pessimisticMove 2 (f₁₂, f₂, f₃, (3 / 5, 2 / 5), f₅₄) =
      (f₁₂, f₂, (1 / 2, 1 / 2), (3 / 5, 2 / 5), f₅₄) :=
  pessimisticMove_2_E3a (f := (f₁₂, f₂, f₃, (3 / 5, 2 / 5), f₅₄)) h22 (by norm_num)

private lemma pm2b {f₁₂ f₂₁ f₅₄ : ℝ} {f₃ f₄ : ℝ × ℝ}
    (h41 : (1 / 2 : ℝ) ≤ f₄.1) :
    pessimisticMove 2 (f₁₂, (f₂₁, 1 / 5), f₃, f₄, f₅₄) =
      (f₁₂, (f₂₁, 1 / 5), (1 / 5, min f₄.1 (4 / 5)), f₄, f₅₄) :=
  pessimisticMove_2_E3b (f := (f₁₂, (f₂₁, 1 / 5), f₃, f₄, f₅₄)) rfl h41

private lemma pm2b_35 {f₁₂ f₂₁ f₅₄ : ℝ} {f₃ : ℝ × ℝ} :
    pessimisticMove 2 (f₁₂, (f₂₁, 1 / 5), f₃, (3 / 5, 2 / 5), f₅₄) =
      (f₁₂, (f₂₁, 1 / 5), (1 / 5, min (3 / 5 : ℝ) (4 / 5)), (3 / 5, 2 / 5), f₅₄) :=
  pessimisticMove_2_E3b (f := (f₁₂, (f₂₁, 1 / 5), f₃, (3 / 5, 2 / 5), f₅₄)) rfl (by norm_num)

private lemma pm3a {f₁₂ f₅₄ : ℝ} {f₂ f₃ f₄ : ℝ × ℝ}
    (h32 : (3 / 5 : ℝ) ≤ f₃.2) (h5 : (2 / 5 : ℝ) ≤ f₅₄) :
    pessimisticMove 3 (f₁₂, f₂, f₃, f₄, f₅₄) = (f₁₂, f₂, f₃, (3 / 5, 2 / 5), f₅₄) :=
  pessimisticMove_3_E4a (f := (f₁₂, f₂, f₃, f₄, f₅₄)) h32 h5

private lemma pm3b {f₁₂ f₃₁ f₅₄ : ℝ} {f₂ f₄ : ℝ × ℝ}
    (h5 : (1 / 2 : ℝ) ≤ f₅₄) :
    pessimisticMove 3 (f₁₂, f₂, (f₃₁, 1 / 2), f₄, f₅₄) =
      (f₁₂, f₂, (f₃₁, 1 / 2), (1 / 2, 1 / 2), f₅₄) :=
  pessimisticMove_3_E4b (f := (f₁₂, f₂, (f₃₁, 1 / 2), f₄, f₅₄)) rfl h5

/-- Profile `f† = (f₁₂, (4/5, 1/5), (1/2, 1/2), (1/2, 1/2), f₅₄)` with `f₁₂ ≥ 4/5`, `f₅₄ ≥ 1/2`
has `nonBRPlayers B f = ∅` and `realizedProfile f = profileA`. -/
lemma terminal_fDag {B : ℝ} (hB : 1 ≤ B) {f₁₂ f₅₄ : ℝ}
    (h1l : (4 / 5 : ℝ) ≤ f₁₂) (h1u : f₁₂ ≤ B)
    (h5l : (1 / 2 : ℝ) ≤ f₅₄) (h5u : f₅₄ ≤ B) :
    nonBRPlayers B (f₁₂, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₅₄) = ∅ ∧
    realizedProfile (f₁₂, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₅₄) = profileA := by
  set f : Profile := (f₁₂, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₅₄)
  have hfeas : f ∈ feasibleSet B := by
    dsimp [f, feasibleSet, simplex2]
    exact ⟨⟨by linarith, h1u⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by linarith, h5u⟩⟩
  refine ⟨nonBRPlayers_eq_empty_of_all fun i => ?_, ?_⟩
  · rw [isBestResponse_iff_clamp_eq_pessimistic hB hfeas i]
    induction i using fin5_cases
    · simp only [f, clampPlayer, pessimisticMove, min_eq_right h1l]
    · rw [pessimisticMove_1_E2 h1l (by norm_num)]
      simp only [f, clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h1l, min_eq_left (by norm_num)⟩
    · rw [pessimisticMove_2_E3b rfl (by norm_num)]
      simp only [f, clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_right (by norm_num), by norm_num⟩
    · rw [pessimisticMove_3_E4b rfl h5l]
      simp only [f, clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_self _, min_eq_left h5l⟩
    · simp only [f, clampPlayer, pessimisticMove, min_eq_right h5l]
  · simp only [f, realizedProfile, profileA, Prod.mk.injEq]
    exact ⟨min_eq_right h1l, min_eq_left (by norm_num), min_self _, min_eq_left h5l⟩

/-- Profile `f‡ = (f₁₂, (4/5, 1/5), (f₃₂, f₃₄), (3/5, 2/5), f₅₄)` with `f₁₂ ≥ 4/5`, `f₅₄ ≥ 2/5`,
`f₃₂ ≥ 1/5`, `f₃₄ ≥ 3/5`, `f₃₂ + f₃₄ ≤ 1` has `nonBRPlayers B f = ∅` and `realizedProfile f = profileB`. -/
lemma terminal_fDdag {B : ℝ} (hB : 1 ≤ B) {f₁₂ f₃₂ f₃₄ f₅₄ : ℝ}
    (h1l : (4 / 5 : ℝ) ≤ f₁₂) (h1u : f₁₂ ≤ B)
    (h31 : (1 / 5 : ℝ) ≤ f₃₂) (h32 : (3 / 5 : ℝ) ≤ f₃₄) (h3s : f₃₂ + f₃₄ ≤ 1)
    (h5l : (2 / 5 : ℝ) ≤ f₅₄) (h5u : f₅₄ ≤ B) :
    nonBRPlayers B (f₁₂, (4 / 5, 1 / 5), (f₃₂, f₃₄), (3 / 5, 2 / 5), f₅₄) = ∅ ∧
    realizedProfile (f₁₂, (4 / 5, 1 / 5), (f₃₂, f₃₄), (3 / 5, 2 / 5), f₅₄) = profileB := by
  set f : Profile := (f₁₂, (4 / 5, 1 / 5), (f₃₂, f₃₄), (3 / 5, 2 / 5), f₅₄)
  have hfeas : f ∈ feasibleSet B := by
    dsimp [f, feasibleSet, simplex2]
    exact ⟨⟨by linarith, h1u⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by linarith, by linarith, h3s⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by linarith, h5u⟩⟩
  refine ⟨nonBRPlayers_eq_empty_of_all fun i => ?_, ?_⟩
  · rw [isBestResponse_iff_clamp_eq_pessimistic hB hfeas i]
    induction i using fin5_cases
    · simp only [f, clampPlayer, pessimisticMove, min_eq_right h1l]
    · rw [pessimisticMove_1_E2 h1l h31]
      simp only [f, clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h1l, min_eq_left h31⟩
    · rw [pessimisticMove_2_E3b rfl (by norm_num)]
      simp only [f, clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_right h31, by rw [min_eq_right h32, min_eq_left (by norm_num)]⟩
    · rw [pessimisticMove_3_E4a h32 h5l]
      simp only [f, clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h32, min_eq_left h5l⟩
    · simp only [f, clampPlayer, pessimisticMove, min_eq_right h5l]
  · simp only [f, realizedProfile, profileB, Prod.mk.injEq]
    exact ⟨min_eq_right h1l, min_eq_left h31, min_eq_right h32, min_eq_left h5l⟩

/-! ### Part 3: Claim C3 (`p1_reaches_both_equilibria`) -/

private lemma setIA_round0 {B : ℝ} (hB : 1 ≤ B) {f₀ : Profile} (hf₀ : f₀ ∈ setIA B) :
    (2 : Fin 5) ∈ nonBRPlayers B f₀ ∧ nonBRPlayers B f₀ ⊆ ({1, 2, 3} : Finset (Fin 5)) := by
  rcases hf₀ with ⟨hfeas, h23, h43, h3s, h54, h12⟩
  have h21_lt : f₀.2.1.1 < 1 / 2 := by linarith [hfeas.2.1.2.2]
  have h45_lt : f₀.2.2.2.1.2 < 1 / 2 := by linarith [hfeas.2.2.2.1.2.2]
  constructor
  · rw [mem_nonBRPlayers, isBestResponse_iff_clamp_eq_pessimistic hB hfeas 2,
      pessimisticMove_2_E3a h23.le h43.le]
    intro heq
    have h31_eq : min f₀.2.2.1.1 f₀.2.1.2 = 1 / 2 := by
      have := congr_arg (fun p : Profile => p.2.2.1.1) heq; dsimp [clampPlayer] at this; exact this
    have h32_eq : min f₀.2.2.1.2 f₀.2.2.2.1.1 = 1 / 2 := by
      have := congr_arg (fun p : Profile => p.2.2.1.2) heq; dsimp [clampPlayer] at this; exact this
    have : f₀.2.2.1.1 ≥ 1 / 2 := h31_eq ▸ min_le_left _ _
    have : f₀.2.2.1.2 ≥ 1 / 2 := h32_eq ▸ min_le_left _ _
    linarith
  · intro i hi
    rw [mem_nonBRPlayers] at hi
    induction i using fin5_cases
    · exfalso; exact hi ((isBestResponse_0_iff hB hfeas).mpr (by linarith))
    · decide
    · decide
    · decide
    · exfalso; exact hi ((isBestResponse_4_iff hB hfeas).mpr (by linarith))

private lemma setIA_after_player2 {B : ℝ} (hB : 1 ≤ B) {f₀ : Profile} (hf₀ : f₀ ∈ setIA B) :
    pessimisticMove 2 f₀ = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) ∧
    nonBRPlayers B (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) = ({1, 3} : Finset (Fin 5)) := by
  rcases hf₀ with ⟨hfeas, h23, h43, _, h54, h12⟩
  have h21_lt : f₀.2.1.1 < 1 / 2 := by linarith [hfeas.2.1.2.2]
  have h45_lt : f₀.2.2.2.1.2 < 1 / 2 := by linarith [hfeas.2.2.2.1.2.2]
  have hf1_eq : pessimisticMove 2 f₀ = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) :=
    pessimisticMove_2_E3a h23.le h43.le
  have hf1_feas : (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) ∈ feasibleSet B :=
    hf1_eq ▸ pessimisticMove_mem_feasible hB hfeas 2
  refine ⟨hf1_eq, nonBRPlayers_eq_of_iff fun i => ?_⟩
  induction i using fin5_cases
  · refine iff_of_false (not_not.mpr ?_) (by decide)
    exact (isBestResponse_0_iff hB hf1_feas).mpr (by linarith)
  · refine iff_of_true ?_ (by decide)
    rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 1, pm1_half h12.le]
    intro heq
    have := congr_arg (fun p : Profile => p.2.1.1) heq
    simp only [clampPlayer] at this
    have : f₀.2.1.1 ≥ 4 / 5 := this ▸ min_le_left _ _
    linarith
  · refine iff_of_false (not_not.mpr ?_) (by decide)
    rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 2, pm2a h23.le h43.le]
    simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
    exact ⟨min_eq_left h23.le, min_eq_left h43.le⟩
  · refine iff_of_true ?_ (by decide)
    rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 3, pm3b h54.le]
    intro heq
    have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
    simp only [clampPlayer] at this
    have : f₀.2.2.2.1.2 ≥ 1 / 2 := this ▸ min_le_left _ _
    linarith
  · refine iff_of_false (not_not.mpr ?_) (by decide)
    exact (isBestResponse_4_iff hB hf1_feas).mpr (by linarith)

private lemma setIA_branch_231 {B : ℝ} (hB : 1 ≤ B) {f₀ : Profile} (hf₀ : f₀ ∈ setIA B)
    {ω : ℕ → Fin 60}
    (h0 : pickFromNonempty (nonBRPlayers B f₀) (ω 0) = some 2)
    (h1 : pickFromNonempty ({1, 3} : Finset (Fin 5)) (ω 1) = some 3) :
    nonBRPlayers B (p1Trajectory B f₀ ω 3) = ∅ ∧
      realizedProfile (p1Trajectory B f₀ ω 3) = profileA := by
  obtain ⟨hf1_eq, hN1⟩ := setIA_after_player2 hB hf₀
  rcases hf₀ with ⟨hfeas, h23, h43, _, h54, h12⟩
  have h21_lt : f₀.2.1.1 < 1 / 2 := by linarith [hfeas.2.1.2.2]
  have ht1 : p1Trajectory B f₀ ω 1 = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) := by
    change p1Step B f₀ (ω 0) = _
    rw [p1Step, h0]; dsimp only; exact hf1_eq
  have ht2 : p1Trajectory B f₀ ω 2 = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) := by
    change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
    rw [ht1, p1Step, hN1, h1]; dsimp only; exact pm3b h54.le
  have hf2_feas : (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) ∈ feasibleSet B :=
    ⟨hfeas.1, hfeas.2.1, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num⟩, hfeas.2.2.2.2⟩
  have hN2 : nonBRPlayers B (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) =
      ({1} : Finset (Fin 5)) := by
    refine nonBRPlayers_eq_of_iff fun i => ?_
    induction i using fin5_cases
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_0_iff hB hf2_feas).mpr (by linarith)
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 1, pm1_half h12.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.1.1) heq
      simp only [clampPlayer] at this
      have : f₀.2.1.1 ≥ 4 / 5 := this ▸ min_le_left _ _
      linarith
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 2, pm2a_half h23.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h23.le, min_self _⟩
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 3, pm3b h54.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_self _, min_eq_left h54.le⟩
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_4_iff hB hf2_feas).mpr h54.le
  have ht3 : p1Trajectory B f₀ ω 3 =
      (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) := by
    change p1Step B (p1Trajectory B f₀ ω 2) (ω 2) = _
    rw [ht2, p1Step, hN2, pickFromNonempty_singleton]; dsimp only
    exact pm1_half h12.le
  rw [ht3]
  exact terminal_fDag hB h12.le hfeas.1.2 h54.le hfeas.2.2.2.2.2

private lemma setIA_branch_213 {B : ℝ} (hB : 1 ≤ B) {f₀ : Profile} (hf₀ : f₀ ∈ setIA B)
    {ω : ℕ → Fin 60}
    (h0 : pickFromNonempty (nonBRPlayers B f₀) (ω 0) = some 2)
    (h1 : pickFromNonempty ({1, 3} : Finset (Fin 5)) (ω 1) = some 1)
    (h2 : pickFromNonempty ({2, 3} : Finset (Fin 5)) (ω 2) = some 3) :
    nonBRPlayers B (p1Trajectory B f₀ ω 3) = ∅ ∧
      realizedProfile (p1Trajectory B f₀ ω 3) = profileA := by
  obtain ⟨hf1_eq, hN1⟩ := setIA_after_player2 hB hf₀
  rcases hf₀ with ⟨hfeas, h23, h43, _, h54, h12⟩
  have h45_lt : f₀.2.2.2.1.2 < 1 / 2 := by linarith [hfeas.2.2.2.1.2.2]
  have ht1 : p1Trajectory B f₀ ω 1 = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) := by
    change p1Step B f₀ (ω 0) = _
    rw [p1Step, h0]; dsimp only; exact hf1_eq
  have ht2 : p1Trajectory B f₀ ω 2 =
      (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) := by
    change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
    rw [ht1, p1Step, hN1, h1]; dsimp only; exact pm1_half h12.le
  have hf2_feas : (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) ∈ feasibleSet B :=
    ⟨hfeas.1, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num⟩, hfeas.2.2.2.1, hfeas.2.2.2.2⟩
  have hN2 : nonBRPlayers B (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) =
      ({2, 3} : Finset (Fin 5)) := by
    refine nonBRPlayers_eq_of_iff fun i => ?_
    induction i using fin5_cases
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_0_iff hB hf2_feas).mpr h12.le
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 1, pm1_half h12.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h12.le, min_eq_left (by norm_num)⟩
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 2, pm2b h43.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.1.2) heq
      simp only [clampPlayer, min_eq_left h43.le] at this
      have hgt : (1 / 2 : ℝ) < min f₀.2.2.2.1.1 (4 / 5) := lt_min h43 (by norm_num)
      linarith
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 3, pm3b h54.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
      simp only [clampPlayer] at this
      have : f₀.2.2.2.1.2 ≥ 1 / 2 := this ▸ min_le_left _ _
      linarith
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_4_iff hB hf2_feas).mpr (by linarith)
  have ht3 : p1Trajectory B f₀ ω 3 =
      (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) := by
    change p1Step B (p1Trajectory B f₀ ω 2) (ω 2) = _
    rw [ht2, p1Step, hN2, h2]; dsimp only; exact pm3b h54.le
  rw [ht3]
  exact terminal_fDag hB h12.le hfeas.1.2 h54.le hfeas.2.2.2.2.2

private lemma setIB_sig_mem {B : ℝ} (hB : 1 ≤ B) {f₀ : Profile} (hf₀ : f₀ ∈ setIB B) :
    (1 : Fin 5) ∈ nonBRPlayers B f₀ ∧
    (3 : Fin 5) ∈ nonBRPlayers B f₀ ∧
    nonBRPlayers B f₀ ⊆ ({1, 2, 3} : Finset (Fin 5)) ∧
    (3 : Fin 5) ∈ nonBRPlayers B (pessimisticMove 1 f₀) ∧
    nonBRPlayers B (pessimisticMove 1 f₀) ⊆ ({2, 3} : Finset (Fin 5)) ∧
    (1 : Fin 5) ∈ nonBRPlayers B (pessimisticMove 3 f₀) ∧
    nonBRPlayers B (pessimisticMove 3 f₀) ⊆ ({1, 2} : Finset (Fin 5)) := by
  rcases hf₀ with ⟨hfeas, h32, h34, h21, h12, h45, h54⟩
  have h1_not : ¬ IsBestResponse B 1 f₀ := by
    rw [isBestResponse_iff_clamp_eq_pessimistic hB hfeas 1, pessimisticMove_1_E2 h12.le h32.le]
    intro heq
    have := congr_arg (fun p : Profile => p.2.1.1) heq
    simp only [clampPlayer, min_eq_left (h21.trans h12).le] at this
    linarith
  have h3_not : ¬ IsBestResponse B 3 f₀ := by
    rw [isBestResponse_iff_clamp_eq_pessimistic hB hfeas 3, pessimisticMove_3_E4a h34.le h54.le]
    intro heq
    have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
    simp only [clampPlayer, min_eq_left (h45.trans h54).le] at this
    linarith
  have hf1_eq : pessimisticMove 1 f₀ =
      (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, f₀.2.2.2.1, f₀.2.2.2.2) :=
    pessimisticMove_1_E2 h12.le h32.le
  have hf1_feas : (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, f₀.2.2.2.1, f₀.2.2.2.2) ∈ feasibleSet B :=
    hf1_eq ▸ pessimisticMove_mem_feasible hB hfeas 1
  have hf3_eq : pessimisticMove 3 f₀ =
      (f₀.1, f₀.2.1, f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) :=
    pessimisticMove_3_E4a h34.le h54.le
  have hf3_feas : (f₀.1, f₀.2.1, f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) ∈ feasibleSet B :=
    hf3_eq ▸ pessimisticMove_mem_feasible hB hfeas 3
  refine ⟨mem_nonBRPlayers.mpr h1_not, mem_nonBRPlayers.mpr h3_not, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [mem_nonBRPlayers] at hi
    induction i using fin5_cases
    · exfalso; exact hi ((isBestResponse_0_iff hB hfeas).mpr (h21.trans h12).le)
    · decide
    · decide
    · decide
    · exfalso; exact hi ((isBestResponse_4_iff hB hfeas).mpr (h45.trans h54).le)
  · rw [mem_nonBRPlayers, hf1_eq, isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 3,
      pm3a h34.le h54.le]
    intro heq
    have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
    simp only [clampPlayer, min_eq_left (h45.trans h54).le] at this
    linarith
  · intro i hi; rw [mem_nonBRPlayers, hf1_eq] at hi
    induction i using fin5_cases
    · exfalso; exact hi ((isBestResponse_0_iff hB hf1_feas).mpr h12.le)
    · exfalso; apply hi
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 1, pm1 h12.le h32.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h12.le, min_eq_left h32.le⟩
    · decide
    · decide
    · exfalso; exact hi ((isBestResponse_4_iff hB hf1_feas).mpr (h45.trans h54).le)
  · rw [mem_nonBRPlayers, hf3_eq, isBestResponse_iff_clamp_eq_pessimistic hB hf3_feas 1,
      pm1 h12.le h32.le]
    intro heq
    have := congr_arg (fun p : Profile => p.2.1.1) heq
    simp only [clampPlayer, min_eq_left (h21.trans h12).le] at this
    linarith
  · intro i hi; rw [mem_nonBRPlayers, hf3_eq] at hi
    induction i using fin5_cases
    · exfalso; exact hi ((isBestResponse_0_iff hB hf3_feas).mpr (h21.trans h12).le)
    · decide
    · decide
    · exfalso; apply hi
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf3_feas 3, pm3a h34.le h54.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h34.le, min_eq_left h54.le⟩
    · exfalso; exact hi ((isBestResponse_4_iff hB hf3_feas).mpr h54.le)

private lemma setIB_branch_13 {B : ℝ} (hB : 1 ≤ B) {f₀ : Profile} (hf₀ : f₀ ∈ setIB B)
    {ω : ℕ → Fin 60}
    (h0 : pickFromNonempty (nonBRPlayers B f₀) (ω 0) = some 1)
    (h1 : pickFromNonempty (nonBRPlayers B (pessimisticMove 1 f₀)) (ω 1) = some 3) :
    nonBRPlayers B (p1Trajectory B f₀ ω 2) = ∅ ∧
      realizedProfile (p1Trajectory B f₀ ω 2) = profileB := by
  rcases hf₀ with ⟨hfeas, h32, h34, _, h12, _, h54⟩
  have ht1 : p1Trajectory B f₀ ω 1 = pessimisticMove 1 f₀ := by
    change p1Step B f₀ (ω 0) = _
    rw [p1Step, h0]
  have ht2 : p1Trajectory B f₀ ω 2 =
      (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) := by
    change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
    rw [ht1, p1Step, h1]; dsimp only
    rw [show pessimisticMove 1 f₀ = (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, f₀.2.2.2.1, f₀.2.2.2.2) from
      pessimisticMove_1_E2 h12.le h32.le]
    exact pm3a h34.le h54.le
  rw [ht2]
  exact terminal_fDdag hB h12.le hfeas.1.2 h32.le h34.le hfeas.2.2.1.2.2 h54.le hfeas.2.2.2.2.2

private lemma setIB_branch_31 {B : ℝ} (hB : 1 ≤ B) {f₀ : Profile} (hf₀ : f₀ ∈ setIB B)
    {ω : ℕ → Fin 60}
    (h0 : pickFromNonempty (nonBRPlayers B f₀) (ω 0) = some 3)
    (h1 : pickFromNonempty (nonBRPlayers B (pessimisticMove 3 f₀)) (ω 1) = some 1) :
    nonBRPlayers B (p1Trajectory B f₀ ω 2) = ∅ ∧
      realizedProfile (p1Trajectory B f₀ ω 2) = profileB := by
  rcases hf₀ with ⟨hfeas, h32, h34, _, h12, _, h54⟩
  have ht1 : p1Trajectory B f₀ ω 1 = pessimisticMove 3 f₀ := by
    change p1Step B f₀ (ω 0) = _
    rw [p1Step, h0]
  have ht2 : p1Trajectory B f₀ ω 2 =
      (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) := by
    change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
    rw [ht1, p1Step, h1]; dsimp only
    rw [pessimisticMove_3_E4a h34.le h54.le]
    exact pm1 h12.le h32.le
  rw [ht2]
  exact terminal_fDdag hB h12.le hfeas.1.2 h32.le h34.le hfeas.2.2.1.2.2 h54.le hfeas.2.2.2.2.2

/-- Claim C3 (Protocol P1): for every initial probability law `μ`,
`P(τ < ∞ ∧ z(τ) = A) ≥ μ(I_A) / 4` and `P(τ < ∞ ∧ z(τ) = B*) ≥ μ(I_B) / 3`,
with both lower bounds strictly positive whenever `μ` has full support on `F`. -/
theorem p1_reaches_both_equilibria (B : ℝ) (hB : 1 ≤ B)
    (μ : Measure Profile) [IsProbabilityMeasure μ] :
    (ENNReal.ofReal (1 / 4 : ℝ) * μ (setIA B) ≤
      (μ.prod p1CoinMeasure)
        { p : Profile × (ℕ → Fin 60) |
          ∃ t : ℕ, nonBRPlayers B (p1Trajectory B p.1 p.2 t) = ∅ ∧
            realizedProfile (p1Trajectory B p.1 p.2 t) = profileA }) ∧
    (ENNReal.ofReal (1 / 3 : ℝ) * μ (setIB B) ≤
      (μ.prod p1CoinMeasure)
        { p : Profile × (ℕ → Fin 60) |
          ∃ t : ℕ, nonBRPlayers B (p1Trajectory B p.1 p.2 t) = ∅ ∧
            realizedProfile (p1Trajectory B p.1 p.2 t) = profileB }) ∧
    (HasFullSupportOn B μ →
      0 < ENNReal.ofReal (1 / 4 : ℝ) * μ (setIA B) ∧
      0 < ENNReal.ofReal (1 / 3 : ℝ) * μ (setIB B)) := by
  have : IsProbabilityMeasure p1CoinMeasure := isProbabilityMeasure_p1CoinMeasure
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `setIA B` lower bound `1/4`
    set E_A : Set (Profile × (ℕ → Fin 60)) :=
      { p | ∃ t : ℕ, nonBRPlayers B (p1Trajectory B p.1 p.2 t) = ∅ ∧
        realizedProfile (p1Trajectory B p.1 p.2 t) = profileA }
    let ℱ_A : Finset (Finset (Fin 5)) :=
      Finset.univ.filter (fun S => (2 : Fin 5) ∈ S ∧ S ⊆ ({1, 2, 3} : Finset (Fin 5)))
    let A_S (S : Finset (Fin 5)) : Set Profile := { f ∈ setIA B | nonBRPlayers B f = S }
    let C₁ (S : Finset (Fin 5)) : Set (ℕ → Fin 60) :=
      { ω | pickFromNonempty S (ω 0) = some 2 ∧
        pickFromNonempty ({1, 3} : Finset (Fin 5)) (ω 1) = some 3 }
    let C₂ (S : Finset (Fin 5)) : Set (ℕ → Fin 60) :=
      { ω | pickFromNonempty S (ω 0) = some 2 ∧
        pickFromNonempty ({1, 3} : Finset (Fin 5)) (ω 1) = some 1 ∧
        pickFromNonempty ({2, 3} : Finset (Fin 5)) (ω 2) = some 3 }
    let C_S (S : Finset (Fin 5)) : Set (ℕ → Fin 60) := C₁ S ∪ C₂ S
    have hA_meas : ∀ S : Finset (Fin 5), MeasurableSet (A_S S) := fun S => by
      have heq : A_S S = setIA B ∩ { f ∈ feasibleSet B | nonBRPlayers B (id f) = S } := by
        ext f; simp only [A_S, mem_ofPred_eq, mem_inter_iff, id_eq]
        exact ⟨fun ⟨hf, hS⟩ => ⟨hf, hf.1, hS⟩, fun ⟨hf, _, hS⟩ => ⟨hf, hS⟩⟩
      rw [heq]
      exact (measurableSet_setIA B).inter
        (measurableSet_nonBRPlayers_comp_eq hB continuous_id (fun _ hf => hf) S)
    have hC1_meas : ∀ S : Finset (Fin 5), MeasurableSet (C₁ S) := fun S =>
      measurableSet_p1_cyl2 (fun k => pickFromNonempty S k = some 2)
        (fun k => pickFromNonempty ({1, 3} : Finset (Fin 5)) k = some 3)
    have hC2_meas : ∀ S : Finset (Fin 5), MeasurableSet (C₂ S) := fun S =>
      measurableSet_p1_cyl3 (fun k => pickFromNonempty S k = some 2)
        (fun k => pickFromNonempty ({1, 3} : Finset (Fin 5)) k = some 1)
        (fun k => pickFromNonempty ({2, 3} : Finset (Fin 5)) k = some 3)
    have hC_meas : ∀ S : Finset (Fin 5), MeasurableSet (C_S S) := fun S =>
      (hC1_meas S).union (hC2_meas S)
    have hC_bound : ∀ S ∈ ℱ_A, ENNReal.ofReal (1 / 4 : ℝ) ≤ p1CoinMeasure (C_S S) := by
      intro S hS
      simp only [ℱ_A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨h2S, hSsub⟩
      have hdisj : Disjoint (C₁ S) (C₂ S) := by
        rw [Set.disjoint_left]; intro ω h1' h2'
        have h13 : (some (3 : Fin 5) : Option (Fin 5)) = some 1 := h1'.2.symm.trans h2'.2.1
        exact absurd h13 (by decide)
      rw [show C_S S = C₁ S ∪ C₂ S from rfl, measure_union hdisj (hC2_meas S)]
      have hm1 : p1CoinMeasure (C₁ S) = (S.card : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
        have h := p1CoinMeasure_cyl2 h2S (show (3 : Fin 5) ∈ ({1, 3} : Finset (Fin 5)) by decide)
        rw [show ({1, 3} : Finset (Fin 5)).card = 2 by decide, Nat.cast_ofNat] at h; exact h
      have hm2 : p1CoinMeasure (C₂ S) = (S.card : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
        have h := p1CoinMeasure_cyl3 h2S (show (1 : Fin 5) ∈ ({1, 3} : Finset (Fin 5)) by decide)
          (show (3 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) by decide)
        rw [show ({1, 3} : Finset (Fin 5)).card = 2 by decide,
          show ({2, 3} : Finset (Fin 5)).card = 2 by decide, Nat.cast_ofNat] at h
        exact h
      have hcard_le : (S.card : ℝ≥0∞) ≤ 3 := by
        have : S.card ≤ 3 := (Finset.card_le_card hSsub).trans (by decide)
        exact_mod_cast this
      have hinv : (3 : ℝ≥0∞)⁻¹ ≤ (S.card : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hcard_le
      rw [hm1, hm2]
      calc ENNReal.ofReal (1 / 4 : ℝ)
          = (3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
            rw [inv_three_eq_ofReal, inv_two_eq_ofReal,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            congr 1; norm_num
        _ ≤ (S.card : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ +
              (S.card : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
            gcongr
    have hsub : (⋃ S ∈ ℱ_A, A_S S ×ˢ C_S S) ⊆ E_A := by
      rintro ⟨f₀, ω⟩ hmem
      simp only [mem_iUnion, mem_prod] at hmem
      rcases hmem with ⟨S, _, ⟨hf₀, hNS⟩, hω⟩
      refine ⟨3, ?_⟩
      rcases hω with ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
      · exact setIA_branch_231 hB hf₀ (by rwa [hNS]) h1
      · exact setIA_branch_213 hB hf₀ (by rwa [hNS]) h1 h2
    have hdisj_A : Set.PairwiseDisjoint (↑ℱ_A : Set (Finset (Fin 5))) A_S := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro f h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hdisj_rect : Set.PairwiseDisjoint (↑ℱ_A : Set (Finset (Fin 5))) (fun S => A_S S ×ˢ C_S S) := by
      intro S₁ h1 S₂ h2 hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨f, ω⟩ ⟨hf1, _⟩ ⟨hf2, _⟩
      exact hne (hf1.2.symm.trans hf2.2)
    have hunion_A : (⋃ S ∈ ℱ_A, A_S S) = setIA B := by
      ext f
      simp only [mem_iUnion, A_S, mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, hf, _⟩; exact hf
      · intro hf
        obtain ⟨h2, hsub3⟩ := setIA_round0 hB hf
        exact ⟨nonBRPlayers B f, by simp [ℱ_A, h2, hsub3], hf, rfl⟩
    calc ENNReal.ofReal (1 / 4 : ℝ) * μ (setIA B)
        = ENNReal.ofReal (1 / 4 : ℝ) * μ (⋃ S ∈ ℱ_A, A_S S) := by rw [hunion_A]
      _ = ENNReal.ofReal (1 / 4 : ℝ) * ∑ S ∈ ℱ_A, μ (A_S S) := by
          rw [measure_biUnion_finset hdisj_A (fun S _ => hA_meas S)]
      _ = ∑ S ∈ ℱ_A, μ (A_S S) * ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ S ∈ ℱ_A, μ (A_S S) * p1CoinMeasure (C_S S) := by
          refine Finset.sum_le_sum fun S hS => by gcongr; exact hC_bound S hS
      _ = ∑ S ∈ ℱ_A, (μ.prod p1CoinMeasure) (A_S S ×ˢ C_S S) := by
          refine Finset.sum_congr rfl fun S _ => (Measure.prod_prod _ _).symm
      _ = (μ.prod p1CoinMeasure) (⋃ S ∈ ℱ_A, A_S S ×ˢ C_S S) := by
          rw [measure_biUnion_finset hdisj_rect (fun S _ => (hA_meas S).prod (hC_meas S))]
      _ ≤ (μ.prod p1CoinMeasure) E_A := measure_mono hsub
  · -- Part 2: `setIB B` lower bound `1/3`
    set E_B : Set (Profile × (ℕ → Fin 60)) :=
      { p | ∃ t : ℕ, nonBRPlayers B (p1Trajectory B p.1 p.2 t) = ∅ ∧
        realizedProfile (p1Trajectory B p.1 p.2 t) = profileB }
    let Sig := Finset (Fin 5) × Finset (Fin 5) × Finset (Fin 5)
    let sigB (f : Profile) : Sig :=
      (nonBRPlayers B f, nonBRPlayers B (pessimisticMove 1 f), nonBRPlayers B (pessimisticMove 3 f))
    let ℱ_B : Finset Sig :=
      Finset.univ.filter fun q =>
        (1 : Fin 5) ∈ q.1 ∧ (3 : Fin 5) ∈ q.1 ∧ q.1 ⊆ ({1, 2, 3} : Finset (Fin 5)) ∧
        (3 : Fin 5) ∈ q.2.1 ∧ q.2.1 ⊆ ({2, 3} : Finset (Fin 5)) ∧
        (1 : Fin 5) ∈ q.2.2 ∧ q.2.2 ⊆ ({1, 2} : Finset (Fin 5))
    let B_q (q : Sig) : Set Profile := { f ∈ setIB B | sigB f = q }
    let D₁ (q : Sig) : Set (ℕ → Fin 60) :=
      { ω | pickFromNonempty q.1 (ω 0) = some 1 ∧ pickFromNonempty q.2.1 (ω 1) = some 3 }
    let D₂ (q : Sig) : Set (ℕ → Fin 60) :=
      { ω | pickFromNonempty q.1 (ω 0) = some 3 ∧ pickFromNonempty q.2.2 (ω 1) = some 1 }
    let D_q (q : Sig) : Set (ℕ → Fin 60) := D₁ q ∪ D₂ q
    have hB_meas : ∀ q : Sig, MeasurableSet (B_q q) := fun q => by
      rcases q with ⟨q1, q2, q3⟩
      have heq : B_q (q1, q2, q3) =
          setIB B ∩
          { f ∈ feasibleSet B | nonBRPlayers B (id f) = q1 } ∩
          { f ∈ feasibleSet B | nonBRPlayers B (pessimisticMove 1 f) = q2 } ∩
          { f ∈ feasibleSet B | nonBRPlayers B (pessimisticMove 3 f) = q3 } := by
        ext f
        simp only [mem_inter_iff, mem_ofPred_eq, id_eq]
        constructor
        · rintro ⟨hf, hsig⟩
          dsimp only [sigB] at hsig
          rw [Prod.mk.injEq, Prod.mk.injEq] at hsig
          exact ⟨⟨⟨hf, hf.1, hsig.1⟩, hf.1, hsig.2.1⟩, hf.1, hsig.2.2⟩
        · rintro ⟨⟨⟨hf, _, h1⟩, _, h2⟩, _, h3⟩
          exact ⟨hf, Prod.ext h1 (Prod.ext h2 h3)⟩
      rw [heq]
      exact (((measurableSet_setIB B).inter
        (measurableSet_nonBRPlayers_comp_eq hB continuous_id (fun _ hf => hf) q1)).inter
        (measurableSet_nonBRPlayers_comp_eq hB (continuous_pessimisticMove 1)
          (fun _ hf => pessimisticMove_mem_feasible hB hf 1) q2)).inter
        (measurableSet_nonBRPlayers_comp_eq hB (continuous_pessimisticMove 3)
          (fun _ hf => pessimisticMove_mem_feasible hB hf 3) q3)
    have hD1_meas : ∀ q : Sig, MeasurableSet (D₁ q) := fun q =>
      measurableSet_p1_cyl2 (fun k => pickFromNonempty q.1 k = some 1)
        (fun k => pickFromNonempty q.2.1 k = some 3)
    have hD2_meas : ∀ q : Sig, MeasurableSet (D₂ q) := fun q =>
      measurableSet_p1_cyl2 (fun k => pickFromNonempty q.1 k = some 3)
        (fun k => pickFromNonempty q.2.2 k = some 1)
    have hD_meas : ∀ q : Sig, MeasurableSet (D_q q) := fun q =>
      (hD1_meas q).union (hD2_meas q)
    have hD_bound : ∀ q ∈ ℱ_B, ENNReal.ofReal (1 / 3 : ℝ) ≤ p1CoinMeasure (D_q q) := by
      intro q hq
      simp only [ℱ_B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨h1q, h3q, hq1sub, h3q21, hq21sub, h1q22, hq22sub⟩
      have hdisj : Disjoint (D₁ q) (D₂ q) := by
        rw [Set.disjoint_left]; intro ω h1' h2'
        have h13 : (some (1 : Fin 5) : Option (Fin 5)) = some 3 := h1'.1.symm.trans h2'.1
        exact absurd h13 (by decide)
      rw [show D_q q = D₁ q ∪ D₂ q from rfl, measure_union hdisj (hD2_meas q)]
      rw [p1CoinMeasure_cyl2 h1q h3q21, p1CoinMeasure_cyl2 h3q h1q22]
      have hc1 : (q.1.card : ℝ≥0∞) ≤ 3 := by
        have : q.1.card ≤ 3 := (Finset.card_le_card hq1sub).trans (by decide)
        exact_mod_cast this
      have hc21 : (q.2.1.card : ℝ≥0∞) ≤ 2 := by
        have : q.2.1.card ≤ 2 := (Finset.card_le_card hq21sub).trans (by decide)
        exact_mod_cast this
      have hc22 : (q.2.2.card : ℝ≥0∞) ≤ 2 := by
        have : q.2.2.card ≤ 2 := (Finset.card_le_card hq22sub).trans (by decide)
        exact_mod_cast this
      have hi1 : (3 : ℝ≥0∞)⁻¹ ≤ (q.1.card : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hc1
      have hi21 : (2 : ℝ≥0∞)⁻¹ ≤ (q.2.1.card : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hc21
      have hi22 : (2 : ℝ≥0∞)⁻¹ ≤ (q.2.2.card : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hc22
      calc ENNReal.ofReal (1 / 3 : ℝ)
          = (3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
            rw [inv_three_eq_ofReal, inv_two_eq_ofReal,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            congr 1; norm_num
        _ ≤ (q.1.card : ℝ≥0∞)⁻¹ * (q.2.1.card : ℝ≥0∞)⁻¹ +
              (q.1.card : ℝ≥0∞)⁻¹ * (q.2.2.card : ℝ≥0∞)⁻¹ := by
            gcongr
    have hsub : (⋃ q ∈ ℱ_B, B_q q ×ˢ D_q q) ⊆ E_B := by
      rintro ⟨f₀, ω⟩ hmem
      simp only [mem_iUnion, mem_prod] at hmem
      rcases hmem with ⟨q, _, ⟨hf₀, hsig⟩, hω⟩
      have hq1 : nonBRPlayers B f₀ = q.1 := congr_arg Prod.fst hsig
      have hq21 : nonBRPlayers B (pessimisticMove 1 f₀) = q.2.1 :=
        congr_arg (fun p : Sig => p.2.1) hsig
      have hq22 : nonBRPlayers B (pessimisticMove 3 f₀) = q.2.2 :=
        congr_arg (fun p : Sig => p.2.2) hsig
      refine ⟨2, ?_⟩
      rcases hω with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact setIB_branch_13 hB hf₀ (by rwa [hq1]) (by rwa [hq21])
      · exact setIB_branch_31 hB hf₀ (by rwa [hq1]) (by rwa [hq22])
    have hdisj_B : Set.PairwiseDisjoint (↑ℱ_B : Set Sig) B_q := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro f h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hdisj_rect : Set.PairwiseDisjoint (↑ℱ_B : Set Sig) (fun q => B_q q ×ˢ D_q q) := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨f, ω⟩ ⟨hf1, _⟩ ⟨hf2, _⟩
      exact hne (hf1.2.symm.trans hf2.2)
    have hunion_B : (⋃ q ∈ ℱ_B, B_q q) = setIB B := by
      ext f
      simp only [mem_iUnion, B_q, mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, hf, _⟩; exact hf
      · intro hf
        have hmem := setIB_sig_mem hB hf
        exact ⟨sigB f, by simp [ℱ_B, sigB, hmem], hf, rfl⟩
    calc ENNReal.ofReal (1 / 3 : ℝ) * μ (setIB B)
        = ENNReal.ofReal (1 / 3 : ℝ) * μ (⋃ q ∈ ℱ_B, B_q q) := by rw [hunion_B]
      _ = ENNReal.ofReal (1 / 3 : ℝ) * ∑ q ∈ ℱ_B, μ (B_q q) := by
          rw [measure_biUnion_finset hdisj_B (fun q _ => hB_meas q)]
      _ = ∑ q ∈ ℱ_B, μ (B_q q) * ENNReal.ofReal (1 / 3 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ q ∈ ℱ_B, μ (B_q q) * p1CoinMeasure (D_q q) := by
          refine Finset.sum_le_sum fun q hq => by gcongr; exact hD_bound q hq
      _ = ∑ q ∈ ℱ_B, (μ.prod p1CoinMeasure) (B_q q ×ˢ D_q q) := by
          refine Finset.sum_congr rfl fun q _ => (Measure.prod_prod _ _).symm
      _ = (μ.prod p1CoinMeasure) (⋃ q ∈ ℱ_B, B_q q ×ˢ D_q q) := by
          rw [measure_biUnion_finset hdisj_rect (fun q _ => (hB_meas q).prod (hD_meas q))]
      _ ≤ (μ.prod p1CoinMeasure) E_B := measure_mono hsub
  · -- Part 3: strict positivity under full support
    intro hsupp
    exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (setIA_pos_of_fullSupport hB hsupp).ne',
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (setIB_pos_of_fullSupport hB hsupp).ne'⟩

/-! ### Part 4: Claim C4 (`p1_uniform_explicit_bounds`) -/

/-- Claim C4 (Uniform initial proposals under P1): exact formulas for `μ_unif(I_A)` and
`μ_unif(I_B)`, explicit limit-welfare atom lower bounds for all `B ≥ 1`, and `1/640`,
`384/390625` at uniform endowment `B = 1`. -/
theorem p1_uniform_explicit_bounds (B : ℝ) (hB : 1 ≤ B) :
    uniformInitLaw B (setIA B) =
      ENNReal.ofReal ((1 / 16 : ℝ) * (1 - 1 / (2 * B)) * (1 - 4 / (5 * B))) ∧
    uniformInitLaw B (setIB B) =
      ENNReal.ofReal ((384 / 15625 : ℝ) * (1 - 4 / (5 * B)) * (1 - 2 / (5 * B))) ∧
    ENNReal.ofReal ((1 / 64 : ℝ) * (1 - 1 / (2 * B)) * (1 - 4 / (5 * B))) ≤
      ((uniformInitLaw B).prod p1CoinMeasure)
        { p : Profile × (ℕ → Fin 60) |
          Tendsto (fun t => socialWelfare (p1Trajectory B p.1 p.2 t)) atTop (𝓝 (1831 / 400)) } ∧
    ENNReal.ofReal ((128 / 15625 : ℝ) * (1 - 4 / (5 * B)) * (1 - 2 / (5 * B))) ≤
      ((uniformInitLaw B).prod p1CoinMeasure)
        { p : Profile × (ℕ → Fin 60) |
          Tendsto (fun t => socialWelfare (p1Trajectory B p.1 p.2 t)) atTop (𝓝 (9 / 2)) } ∧
    (B = 1 →
      ENNReal.ofReal (1 / 640 : ℝ) ≤
        ((uniformInitLaw 1).prod p1CoinMeasure)
          { p : Profile × (ℕ → Fin 60) |
            Tendsto (fun t => socialWelfare (p1Trajectory 1 p.1 p.2 t)) atTop (𝓝 (1831 / 400)) } ∧
      ENNReal.ofReal (384 / 390625 : ℝ) ≤
        ((uniformInitLaw 1).prod p1CoinMeasure)
          { p : Profile × (ℕ → Fin 60) |
            Tendsto (fun t => socialWelfare (p1Trajectory 1 p.1 p.2 t)) atTop (𝓝 (9 / 2)) }) := by
  have hB_pos : 0 < B := by linarith
  have : IsProbabilityMeasure (uniformInitLaw B) := isProbabilityMeasure_uniformInitLaw hB_pos
  have hIA := uniformInitLaw_setIA hB
  have hIB := uniformInitLaw_setIB hB
  obtain ⟨hC3A, hC3B, _⟩ := p1_reaches_both_equilibria B hB (uniformInitLaw B)
  have hsubA :
      { p : Profile × (ℕ → Fin 60) |
        ∃ t : ℕ, nonBRPlayers B (p1Trajectory B p.1 p.2 t) = ∅ ∧
          realizedProfile (p1Trajectory B p.1 p.2 t) = profileA } ⊆
      { p : Profile × (ℕ → Fin 60) |
        Tendsto (fun t => socialWelfare (p1Trajectory B p.1 p.2 t)) atTop (𝓝 (1831 / 400)) } := by
    rintro ⟨f₀, ω⟩ ⟨t₀, hstop, hreal⟩
    have hsw := socialWelfare_of_profileA hreal
    rw [← hsw]; exact tendsto_socialWelfare_of_p1_stop hstop
  have hsubB :
      { p : Profile × (ℕ → Fin 60) |
        ∃ t : ℕ, nonBRPlayers B (p1Trajectory B p.1 p.2 t) = ∅ ∧
          realizedProfile (p1Trajectory B p.1 p.2 t) = profileB } ⊆
      { p : Profile × (ℕ → Fin 60) |
        Tendsto (fun t => socialWelfare (p1Trajectory B p.1 p.2 t)) atTop (𝓝 (9 / 2)) } := by
    rintro ⟨f₀, ω⟩ ⟨t₀, hstop, hreal⟩
    have hsw := socialWelfare_of_profileB hreal
    rw [← hsw]; exact tendsto_socialWelfare_of_p1_stop hstop
  have hboundA :
      ENNReal.ofReal ((1 / 64 : ℝ) * (1 - 1 / (2 * B)) * (1 - 4 / (5 * B))) ≤
        ((uniformInitLaw B).prod p1CoinMeasure)
          { p : Profile × (ℕ → Fin 60) |
            Tendsto (fun t => socialWelfare (p1Trajectory B p.1 p.2 t)) atTop (𝓝 (1831 / 400)) } := by
    calc ENNReal.ofReal ((1 / 64 : ℝ) * (1 - 1 / (2 * B)) * (1 - 4 / (5 * B)))
        = ENNReal.ofReal (1 / 4 : ℝ) * uniformInitLaw B (setIA B) := by
          rw [hIA, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ _ := hC3A.trans (measure_mono hsubA)
  have hboundB :
      ENNReal.ofReal ((128 / 15625 : ℝ) * (1 - 4 / (5 * B)) * (1 - 2 / (5 * B))) ≤
        ((uniformInitLaw B).prod p1CoinMeasure)
          { p : Profile × (ℕ → Fin 60) |
            Tendsto (fun t => socialWelfare (p1Trajectory B p.1 p.2 t)) atTop (𝓝 (9 / 2)) } := by
    calc ENNReal.ofReal ((128 / 15625 : ℝ) * (1 - 4 / (5 * B)) * (1 - 2 / (5 * B)))
        = ENNReal.ofReal (1 / 3 : ℝ) * uniformInitLaw B (setIB B) := by
          rw [hIB, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ _ := hC3B.trans (measure_mono hsubB)
  refine ⟨hIA, hIB, hboundA, hboundB, ?_⟩
  rintro rfl
  refine ⟨?_, ?_⟩
  · rw [show ((1 / 64 : ℝ) * (1 - 1 / (2 * 1)) * (1 - 4 / (5 * 1))) = 1 / 640 by norm_num] at hboundA
    exact hboundA
  · rw [show ((128 / 15625 : ℝ) * (1 - 4 / (5 * 1)) * (1 - 2 / (5 * 1))) = 384 / 390625 by norm_num] at hboundB
    exact hboundB

/-! ### Part 5: Claim C5 (`p2_absorption_bounds`) -/

/-- Absorbing set `S_A` for Protocol P2. -/
def setSA (B : ℝ) : Set Profile :=
  { f ∈ feasibleSet B |
    f.2.1 = (4 / 5, 1 / 5) ∧ f.2.2.2.1 = (1 / 2, 1 / 2) ∧
    (1 / 5 : ℝ) ≤ f.2.2.1.1 ∧ f.2.2.1.2 = 1 / 2 ∧
    (4 / 5 : ℝ) ≤ f.1 ∧ (1 / 2 : ℝ) ≤ f.2.2.2.2 }

/-- Absorbing set `S_B` for Protocol P2. -/
def setSB (B : ℝ) : Set Profile :=
  { f ∈ feasibleSet B |
    f.2.1 = (4 / 5, 1 / 5) ∧ f.2.2.2.1 = (3 / 5, 2 / 5) ∧
    (1 / 5 : ℝ) ≤ f.2.2.1.1 ∧ (3 / 5 : ℝ) ≤ f.2.2.1.2 ∧
    (4 / 5 : ℝ) ≤ f.1 ∧ (2 / 5 : ℝ) ≤ f.2.2.2.2 }

lemma realizedProfile_of_mem_setSA {B : ℝ} {f : Profile} (hf : f ∈ setSA B) :
    realizedProfile f = profileA := by
  rcases hf with ⟨_, h2, h4, h31, h32, h1, h5⟩
  rcases f with ⟨f1, f2, ⟨f31, f32⟩, f4, f5⟩
  simp only at h2 h4 h31 h32 h1 h5
  subst h2; subst h4; subst h32
  simp only [realizedProfile, profileA, Prod.mk.injEq]
  exact ⟨min_eq_right h1, min_eq_left h31, min_self _, min_eq_left h5⟩

lemma realizedProfile_of_mem_setSB {B : ℝ} {f : Profile} (hf : f ∈ setSB B) :
    realizedProfile f = profileB := by
  rcases hf with ⟨_, h2, h4, h31, h32, h1, h5⟩
  rcases f with ⟨f1, f2, ⟨f31, f32⟩, f4, f5⟩
  simp only at h2 h4 h31 h32 h1 h5
  subst h2; subst h4
  simp only [realizedProfile, profileB, Prod.mk.injEq]
  exact ⟨min_eq_right h1, min_eq_left h31, min_eq_right h32, min_eq_left h5⟩

lemma pessimisticMove_mem_setSA {B : ℝ} (hB : 1 ≤ B) {f : Profile} (hf : f ∈ setSA B) (i : Fin 5) :
    pessimisticMove i f ∈ setSA B := by
  have hfeas_next := pessimisticMove_mem_feasible hB hf.1 i
  rcases hf with ⟨_, h2, h4, h31, h32, h1, h5⟩
  have h21 : f.2.1.1 = 4 / 5 := congr_arg Prod.fst h2
  have h22 : f.2.1.2 = 1 / 5 := congr_arg Prod.snd h2
  have h41 : f.2.2.2.1.1 = 1 / 2 := congr_arg Prod.fst h4
  have h42 : f.2.2.2.1.2 = 1 / 2 := congr_arg Prod.snd h4
  induction i using fin5_cases
  · exact ⟨hfeas_next, h2, h4, h31, h32, by simp [pessimisticMove, h21], h5⟩
  · rw [pessimisticMove_1_E2 h1 h31] at hfeas_next ⊢
    exact ⟨hfeas_next, rfl, h4, h31, h32, h1, h5⟩
  · rw [pessimisticMove_2_E3b h22 (by linarith)] at hfeas_next ⊢
    exact ⟨hfeas_next, h2, h4, le_rfl, by simp [h41]; norm_num, h1, h5⟩
  · rw [pessimisticMove_3_E4b h32 h5] at hfeas_next ⊢
    exact ⟨hfeas_next, h2, rfl, h31, h32, h1, h5⟩
  · exact ⟨hfeas_next, h2, h4, h31, h32, h1, by simp [pessimisticMove, h42]⟩

lemma pessimisticMove_mem_setSB {B : ℝ} (hB : 1 ≤ B) {f : Profile} (hf : f ∈ setSB B) (i : Fin 5) :
    pessimisticMove i f ∈ setSB B := by
  have hfeas_next := pessimisticMove_mem_feasible hB hf.1 i
  rcases hf with ⟨_, h2, h4, h31, h32, h1, h5⟩
  have h21 : f.2.1.1 = 4 / 5 := congr_arg Prod.fst h2
  have h22 : f.2.1.2 = 1 / 5 := congr_arg Prod.snd h2
  have h41 : f.2.2.2.1.1 = 3 / 5 := congr_arg Prod.fst h4
  have h42 : f.2.2.2.1.2 = 2 / 5 := congr_arg Prod.snd h4
  induction i using fin5_cases
  · exact ⟨hfeas_next, h2, h4, h31, h32, by simp [pessimisticMove, h21], h5⟩
  · rw [pessimisticMove_1_E2 h1 h31] at hfeas_next ⊢
    exact ⟨hfeas_next, rfl, h4, h31, h32, h1, h5⟩
  · rw [pessimisticMove_2_E3b h22 (by linarith)] at hfeas_next ⊢
    exact ⟨hfeas_next, h2, h4, le_rfl, by simp [h41]; norm_num, h1, h5⟩
  · rw [pessimisticMove_3_E4a h32 h5] at hfeas_next ⊢
    exact ⟨hfeas_next, h2, rfl, h31, h32, h1, h5⟩
  · exact ⟨hfeas_next, h2, h4, h31, h32, h1, by simp [pessimisticMove, h42]⟩

lemma p2Trajectory_mem_setSA_of_le {B : ℝ} (hB : 1 ≤ B) {f₀ : Profile} {σ : ℕ → Fin 5} {t₀ t : ℕ}
    (h0 : p2Trajectory f₀ σ t₀ ∈ setSA B) (ht : t₀ ≤ t) :
    p2Trajectory f₀ σ t ∈ setSA B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => exact h0
  | succ d ih =>
    rw [← Nat.add_assoc, p2Trajectory]
    exact pessimisticMove_mem_setSA hB ih (σ (t₀ + d))

lemma p2Trajectory_mem_setSB_of_le {B : ℝ} (hB : 1 ≤ B) {f₀ : Profile} {σ : ℕ → Fin 5} {t₀ t : ℕ}
    (h0 : p2Trajectory f₀ σ t₀ ∈ setSB B) (ht : t₀ ≤ t) :
    p2Trajectory f₀ σ t ∈ setSB B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => exact h0
  | succ d ih =>
    rw [← Nat.add_assoc, p2Trajectory]
    exact pessimisticMove_mem_setSB hB ih (σ (t₀ + d))

/-- Claim C5 (Protocol P2): for every initial probability law `μ`,
`P(∀ t ≥ 3, z(t) = A) ≥ (2/125) μ(I_A)` and `P(∀ t ≥ 2, z(t) = B*) ≥ (2/25) μ(I_B)`. -/
theorem p2_absorption_bounds (B : ℝ) (hB : 1 ≤ B)
    (μ : Measure Profile) [IsProbabilityMeasure μ] :
    (ENNReal.ofReal (2 / 125 : ℝ) * μ (setIA B) ≤
      (μ.prod p2CoinMeasure)
        { p : Profile × (ℕ → Fin 5) |
          ∀ t : ℕ, 3 ≤ t → realizedProfile (p2Trajectory p.1 p.2 t) = profileA }) ∧
    (ENNReal.ofReal (2 / 25 : ℝ) * μ (setIB B) ≤
      (μ.prod p2CoinMeasure)
        { p : Profile × (ℕ → Fin 5) |
          ∀ t : ℕ, 2 ≤ t → realizedProfile (p2Trajectory p.1 p.2 t) = profileB }) := by
  have : IsProbabilityMeasure p2CoinMeasure := isProbabilityMeasure_p2CoinMeasure
  constructor
  · -- Part 1: `setIA B` with move sequences `(2, 1, 3)` and `(2, 3, 1)`
    let C₁ : Set (ℕ → Fin 5) := { σ | σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 3 }
    let C₂ : Set (ℕ → Fin 5) := { σ | σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 1 }
    have hC2_meas : MeasurableSet C₂ :=
      measurableSet_p2_cyl3 (· = 2) (· = 3) (· = 1)
    have hdisj : Disjoint C₁ C₂ := by
      rw [Set.disjoint_left]; intro σ h1 h2
      have : (1 : Fin 5) = 3 := h1.2.1.symm.trans h2.2.1
      exact absurd this (by decide)
    have hmeas_C : p2CoinMeasure (C₁ ∪ C₂) = ENNReal.ofReal (2 / 125 : ℝ) := by
      rw [measure_union hdisj hC2_meas, p2CoinMeasure_cyl3, p2CoinMeasure_cyl3,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1; norm_num
    have hsub :
        setIA B ×ˢ (C₁ ∪ C₂) ⊆
          { p : Profile × (ℕ → Fin 5) |
            ∀ t : ℕ, 3 ≤ t → realizedProfile (p2Trajectory p.1 p.2 t) = profileA } := by
      rintro ⟨f₀, σ⟩ ⟨hf₀, hσ⟩ t ht
      dsimp only at hf₀ hσ
      rcases hf₀ with ⟨hfeas, h23, h43, _, h54, h12⟩
      have hf3_mem : p2Trajectory f₀ σ 3 ∈ setSA B := by
        have hf3_eq : p2Trajectory f₀ σ 3 =
            (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) := by
          rcases hσ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
          · change pessimisticMove (σ 2) (pessimisticMove (σ 1) (pessimisticMove (σ 0) f₀)) = _
            rw [h0, h1, h2,
              show pessimisticMove 2 f₀ =
                (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) from
                  pessimisticMove_2_E3a h23.le h43.le,
              pm1_half h12.le, pm3b h54.le]
          · change pessimisticMove (σ 2) (pessimisticMove (σ 1) (pessimisticMove (σ 0) f₀)) = _
            rw [h0, h1, h2,
              show pessimisticMove 2 f₀ =
                (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) from
                  pessimisticMove_2_E3a h23.le h43.le,
              pm3b h54.le, pm1_half h12.le]
        rw [hf3_eq]
        exact ⟨⟨hfeas.1, ⟨by norm_num, by norm_num, by norm_num⟩,
            ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
            hfeas.2.2.2.2⟩, rfl, rfl, by norm_num, rfl, h12.le, h54.le⟩
      exact realizedProfile_of_mem_setSA (p2Trajectory_mem_setSA_of_le hB hf3_mem ht)
    calc ENNReal.ofReal (2 / 125 : ℝ) * μ (setIA B)
        = μ (setIA B) * p2CoinMeasure (C₁ ∪ C₂) := by rw [hmeas_C, mul_comm]
      _ = (μ.prod p2CoinMeasure) (setIA B ×ˢ (C₁ ∪ C₂)) := (Measure.prod_prod _ _).symm
      _ ≤ _ := measure_mono hsub
  · -- Part 2: `setIB B` with move sequences `(1, 3)` and `(3, 1)`
    let C₁ : Set (ℕ → Fin 5) := { σ | σ 0 = 1 ∧ σ 1 = 3 }
    let C₂ : Set (ℕ → Fin 5) := { σ | σ 0 = 3 ∧ σ 1 = 1 }
    have hC2_meas : MeasurableSet C₂ :=
      measurableSet_p2_cyl2 (· = 3) (· = 1)
    have hdisj : Disjoint C₁ C₂ := by
      rw [Set.disjoint_left]; intro σ h1 h2
      have : (1 : Fin 5) = 3 := h1.1.symm.trans h2.1
      exact absurd this (by decide)
    have hmeas_C : p2CoinMeasure (C₁ ∪ C₂) = ENNReal.ofReal (2 / 25 : ℝ) := by
      rw [measure_union hdisj hC2_meas, p2CoinMeasure_cyl2, p2CoinMeasure_cyl2,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1; norm_num
    have hsub :
        setIB B ×ˢ (C₁ ∪ C₂) ⊆
          { p : Profile × (ℕ → Fin 5) |
            ∀ t : ℕ, 2 ≤ t → realizedProfile (p2Trajectory p.1 p.2 t) = profileB } := by
      rintro ⟨f₀, σ⟩ ⟨hf₀, hσ⟩ t ht
      dsimp only at hf₀ hσ
      rcases hf₀ with ⟨hfeas, h32, h34, _, h12, _, h54⟩
      have hf2_mem : p2Trajectory f₀ σ 2 ∈ setSB B := by
        have hf2_eq : p2Trajectory f₀ σ 2 =
            (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) := by
          rcases hσ with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · change pessimisticMove (σ 1) (pessimisticMove (σ 0) f₀) = _
            rw [h0, h1,
              show pessimisticMove 1 f₀ =
                (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, f₀.2.2.2.1, f₀.2.2.2.2) from
                  pessimisticMove_1_E2 h12.le h32.le,
              pm3a h34.le h54.le]
          · change pessimisticMove (σ 1) (pessimisticMove (σ 0) f₀) = _
            rw [h0, h1, pessimisticMove_3_E4a h34.le h54.le, pm1 h12.le h32.le]
        rw [hf2_eq]
        exact ⟨⟨hfeas.1, ⟨by norm_num, by norm_num, by norm_num⟩,
            hfeas.2.2.1, ⟨by norm_num, by norm_num, by norm_num⟩,
            hfeas.2.2.2.2⟩, rfl, rfl, h32.le, h34.le, h12.le, h54.le⟩
      exact realizedProfile_of_mem_setSB (p2Trajectory_mem_setSB_of_le hB hf2_mem ht)
    calc ENNReal.ofReal (2 / 25 : ℝ) * μ (setIB B)
        = μ (setIB B) * p2CoinMeasure (C₁ ∪ C₂) := by rw [hmeas_C, mul_comm]
      _ = (μ.prod p2CoinMeasure) (setIB B ×ˢ (C₁ ∪ C₂)) := (Measure.prod_prod _ _).symm
      _ ≤ _ := measure_mono hsub

/-! ### Part 6: Claim C7 (`p1_exact_law_on_L`) — Complete 9-Leaf Decision Tree on `L` -/

private lemma profileA_ne_profileB : profileA ≠ profileB := by
  intro h
  have := congr_arg (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1) h
  norm_num [profileA, profileB] at this

private lemma setL_round0 {B : ℝ} (hB : 1 ≤ B) {f₀ : Profile} (hf₀ : f₀ ∈ setL B) :
    nonBRPlayers B f₀ = ({1, 2, 3} : Finset (Fin 5)) := by
  rcases hf₀ with ⟨hfeas, h23, h32, h34, h43, h12, h54⟩
  have h21_lt : f₀.2.1.1 < 1 / 2 := by linarith [hfeas.2.1.2.2]
  have h45_lt : f₀.2.2.2.1.2 < 1 / 5 := by linarith [hfeas.2.2.2.1.2.2]
  refine nonBRPlayers_eq_of_iff fun i => ?_
  induction i using fin5_cases
  · refine iff_of_false (not_not.mpr ?_) (by decide)
    exact (isBestResponse_0_iff hB hfeas).mpr (by linarith)
  · refine iff_of_true ?_ (by decide)
    rw [isBestResponse_iff_clamp_eq_pessimistic hB hfeas 1, pessimisticMove_1_E2 h12.le h32.le]
    intro heq
    have := congr_arg (fun p : Profile => p.2.1.1) heq
    simp only [clampPlayer, min_eq_left (by linarith : f₀.2.1.1 ≤ f₀.1)] at this
    linarith
  · refine iff_of_true ?_ (by decide)
    rw [isBestResponse_iff_clamp_eq_pessimistic hB hfeas 2,
      pessimisticMove_2_E3a h23.le (by linarith)]
    intro heq
    have := congr_arg (fun p : Profile => p.2.2.1.2) heq
    simp only [clampPlayer] at this
    have hgt : (3 / 5 : ℝ) < min f₀.2.2.1.2 f₀.2.2.2.1.1 := lt_min h34 (by linarith)
    linarith
  · refine iff_of_true ?_ (by decide)
    rw [isBestResponse_iff_clamp_eq_pessimistic hB hfeas 3,
      pessimisticMove_3_E4a h34.le (by linarith)]
    intro heq
    have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
    simp only [clampPlayer, min_eq_left (by linarith : f₀.2.2.2.1.2 ≤ f₀.2.2.2.2)] at this
    linarith
  · refine iff_of_false (not_not.mpr ?_) (by decide)
    exact (isBestResponse_4_iff hB hfeas).mpr (by linarith)

/-- Helper: from `(f₁₂, (4/5, 1/5), (1/5, 4/5), f₄, f₅₄)` with `f₁₂ > 4/5`, `f₅₄ > 1/2`, `f₄₅ < 1/5`,
`nonBRPlayers = {3}` and one more move reaches `f‡` (`nonBRPlayers = ∅`, `z = B*`). -/
private lemma setL_step_to_B_from_3_15_45 {B : ℝ} (hB : 1 ≤ B) {f₁₂ f₄₁ f₄₂ f₅₄ : ℝ}
    (h1l : (4 / 5 : ℝ) < f₁₂) (h1u : f₁₂ ≤ B)
    (h41 : 0 ≤ f₄₁) (h42 : 0 ≤ f₄₂) (h4s : f₄₁ + f₄₂ ≤ 1) (h42_lt : f₄₂ < 1 / 5)
    (h5l : (1 / 2 : ℝ) < f₅₄) (h5u : f₅₄ ≤ B) :
    nonBRPlayers B (f₁₂, (4 / 5, 1 / 5), (1 / 5, 4 / 5), (f₄₁, f₄₂), f₅₄) = ({3} : Finset (Fin 5)) ∧
    ∀ k : Fin 60,
      nonBRPlayers B (p1Step B (f₁₂, (4 / 5, 1 / 5), (1 / 5, 4 / 5), (f₄₁, f₄₂), f₅₄) k) = ∅ ∧
      realizedProfile (p1Step B (f₁₂, (4 / 5, 1 / 5), (1 / 5, 4 / 5), (f₄₁, f₄₂), f₅₄) k) = profileB := by
  set f : Profile := (f₁₂, (4 / 5, 1 / 5), (1 / 5, 4 / 5), (f₄₁, f₄₂), f₅₄)
  have hfeas : f ∈ feasibleSet B := by
    dsimp [f, feasibleSet, simplex2]
    exact ⟨⟨by linarith, h1u⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num⟩, ⟨h41, h42, h4s⟩, ⟨by linarith, h5u⟩⟩
  have hN : nonBRPlayers B f = ({3} : Finset (Fin 5)) := by
    refine nonBRPlayers_eq_of_iff fun i => ?_
    induction i using fin5_cases
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_0_iff hB hfeas).mpr h1l.le
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hfeas 1, pessimisticMove_1_E2 h1l.le le_rfl]
      simp only [f, clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h1l.le, min_self _⟩
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hfeas 2]
      simp only [f, clampPlayer, pessimisticMove, Prod.mk.injEq, true_and, and_true]
      have hmax1 : max (1 / 2 : ℝ) (1 - f₄₁) ≥ 1 / 2 := le_max_left _ _
      have hmax2 : max (1 / 2 : ℝ) (1 - (1 / 5 : ℝ)) = 4 / 5 := by norm_num
      exact ⟨by rw [min_self, min_eq_left (by linarith)], by rw [hmax2, min_comm]⟩
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hfeas 3,
        pessimisticMove_3_E4a (by norm_num) (by linarith)]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
      simp only [f, clampPlayer, min_eq_left (by linarith : f₄₂ ≤ f₅₄)] at this
      linarith
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_4_iff hB hfeas).mpr (by linarith)
  refine ⟨hN, fun k => ?_⟩
  have hstep : p1Step B f k = (f₁₂, (4 / 5, 1 / 5), (1 / 5, 4 / 5), (3 / 5, 2 / 5), f₅₄) := by
    rw [p1Step, hN, pickFromNonempty_singleton]
    exact pessimisticMove_3_E4a (by norm_num) (by linarith)
  rw [hstep]
  exact terminal_fDdag hB h1l.le h1u le_rfl (by norm_num) (by norm_num) (by linarith) h5u

/-- Claim C7 (Exact P1 terminal law on `L`): for every `f₀ ∈ L`, every P1 trajectory stops
within `4` moves with exact terminal distribution `{A: 3/8, B*: 5/8}`, and
`μ_unif(L) = (1/2500)(1 - 1/(2B))(1 - 4/(5B))`. -/
theorem p1_exact_law_on_L (B : ℝ) (hB : 1 ≤ B) :
    (∀ f₀ ∈ setL B,
      (∀ ω : ℕ → Fin 60, nonBRPlayers B (p1Trajectory B f₀ ω 4) = ∅) ∧
      p1CoinMeasure { ω : ℕ → Fin 60 |
        realizedProfile (p1Trajectory B f₀ ω 4) = profileA } = ENNReal.ofReal (3 / 8 : ℝ) ∧
      p1CoinMeasure { ω : ℕ → Fin 60 |
        realizedProfile (p1Trajectory B f₀ ω 4) = profileB } = ENNReal.ofReal (5 / 8 : ℝ)) ∧
    uniformInitLaw B (setL B) =
      ENNReal.ofReal ((1 / 2500 : ℝ) * (1 - 1 / (2 * B)) * (1 - 4 / (5 * B))) := by
  refine ⟨fun f₀ hf₀ => ?_, uniformInitLaw_setL hB⟩
  have hN0 := setL_round0 hB hf₀
  rcases hf₀ with ⟨hfeas, h23, h32, h34, h43, h12, h54⟩
  have h21_lt : f₀.2.1.1 < 1 / 2 := by linarith [hfeas.2.1.2.2]
  have h45_lt : f₀.2.2.2.1.2 < 1 / 5 := by linarith [hfeas.2.2.2.1.2.2]
  have h34_lt : f₀.2.2.1.2 < 4 / 5 := by linarith [hfeas.2.2.1.2.2]
  -- Define the 9 disjoint leaf cylinder sets
  let L1 : Set (ℕ → Fin 60) :=
    { ω | pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) (ω 0) = some 2 ∧
          pickFromNonempty ({1, 3} : Finset (Fin 5)) (ω 1) = some 3 }
  let L2 : Set (ℕ → Fin 60) :=
    { ω | pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) (ω 0) = some 2 ∧
          pickFromNonempty ({1, 3} : Finset (Fin 5)) (ω 1) = some 1 ∧
          pickFromNonempty ({2, 3} : Finset (Fin 5)) (ω 2) = some 3 }
  let L3 : Set (ℕ → Fin 60) :=
    { ω | pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) (ω 0) = some 2 ∧
          pickFromNonempty ({1, 3} : Finset (Fin 5)) (ω 1) = some 1 ∧
          pickFromNonempty ({2, 3} : Finset (Fin 5)) (ω 2) = some 2 }
  let L4 : Set (ℕ → Fin 60) :=
    { ω | pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) (ω 0) = some 1 ∧
          pickFromNonempty ({2, 3} : Finset (Fin 5)) (ω 1) = some 2 }
  let L5 : Set (ℕ → Fin 60) :=
    { ω | pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) (ω 0) = some 1 ∧
          pickFromNonempty ({2, 3} : Finset (Fin 5)) (ω 1) = some 3 }
  let L6 : Set (ℕ → Fin 60) :=
    { ω | pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) (ω 0) = some 3 ∧
          pickFromNonempty ({1, 2} : Finset (Fin 5)) (ω 1) = some 1 }
  let L7 : Set (ℕ → Fin 60) :=
    { ω | pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) (ω 0) = some 3 ∧
          pickFromNonempty ({1, 2} : Finset (Fin 5)) (ω 1) = some 2 ∧
          pickFromNonempty ({1, 3} : Finset (Fin 5)) (ω 2) = some 3 }
  let L8 : Set (ℕ → Fin 60) :=
    { ω | pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) (ω 0) = some 3 ∧
          pickFromNonempty ({1, 2} : Finset (Fin 5)) (ω 1) = some 2 ∧
          pickFromNonempty ({1, 3} : Finset (Fin 5)) (ω 2) = some 1 ∧
          pickFromNonempty ({2, 3} : Finset (Fin 5)) (ω 3) = some 2 }
  let L9 : Set (ℕ → Fin 60) :=
    { ω | pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) (ω 0) = some 3 ∧
          pickFromNonempty ({1, 2} : Finset (Fin 5)) (ω 1) = some 2 ∧
          pickFromNonempty ({1, 3} : Finset (Fin 5)) (ω 2) = some 1 ∧
          pickFromNonempty ({2, 3} : Finset (Fin 5)) (ω 3) = some 3 }
  -- Helper: evaluate step 1 after first mover `2` (same as `I_A`, except `f₃₂ + f₃₄` may equal 1)
  have h43_half : (1 / 2 : ℝ) ≤ f₀.2.2.2.1.1 := by linarith
  have h54_25 : (2 / 5 : ℝ) ≤ f₀.2.2.2.2 := by linarith
  have h_after2 :
      pessimisticMove 2 f₀ = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) ∧
      nonBRPlayers B (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) = ({1, 3} : Finset (Fin 5)) := by
    have hf1_eq : pessimisticMove 2 f₀ = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) :=
      pessimisticMove_2_E3a h23.le h43_half
    have hf1_feas : (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) ∈ feasibleSet B :=
      ⟨hfeas.1, hfeas.2.1, ⟨by norm_num, by norm_num, by norm_num⟩, hfeas.2.2.2.1, hfeas.2.2.2.2⟩
    refine ⟨hf1_eq, nonBRPlayers_eq_of_iff fun i => ?_⟩
    induction i using fin5_cases
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_0_iff hB hf1_feas).mpr (by linarith)
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 1, pm1_half h12.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.1.1) heq
      simp only [clampPlayer, min_eq_left (by linarith : f₀.2.1.1 ≤ f₀.1)] at this
      linarith
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 2, pm2a h23.le h43_half]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h23.le, min_eq_left h43_half⟩
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 3, pm3b h54.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
      simp only [clampPlayer, min_eq_left (by linarith : f₀.2.2.2.1.2 ≤ f₀.2.2.2.2)] at this
      linarith
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_4_iff hB hf1_feas).mpr (by linarith)
  -- Helper: evaluate `(f₁₂, (4/5, 1/5), (1/2, 1/2), f₄, f₅₄)` after moves `(2, 1)`
  have h_after21 :
      nonBRPlayers B (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) =
        ({2, 3} : Finset (Fin 5)) := by
    have hf2_feas : (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) ∈ feasibleSet B :=
      ⟨hfeas.1, ⟨by norm_num, by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num, by norm_num⟩, hfeas.2.2.2.1, hfeas.2.2.2.2⟩
    refine nonBRPlayers_eq_of_iff fun i => ?_
    induction i using fin5_cases
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_0_iff hB hf2_feas).mpr h12.le
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 1, pm1_half h12.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h12.le, min_eq_left (by norm_num)⟩
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 2, pm2b h43_half]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.1.2) heq
      simp only [clampPlayer, min_eq_left h43_half, min_eq_right h43.le] at this
      norm_num at this
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 3, pm3b h54.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
      simp only [clampPlayer, min_eq_left (by linarith : f₀.2.2.2.1.2 ≤ f₀.2.2.2.2)] at this
      linarith
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_4_iff hB hf2_feas).mpr (by linarith)
  -- Helper: evaluate `(f₁₂, f₂, (1/2, 1/2), (1/2, 1/2), f₅₄)`
  have h_after23 :
      nonBRPlayers B (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) = ({1} : Finset (Fin 5)) := by
    have hf2_feas : (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) ∈ feasibleSet B :=
      ⟨hfeas.1, hfeas.2.1, ⟨by norm_num, by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num, by norm_num⟩, hfeas.2.2.2.2⟩
    refine nonBRPlayers_eq_of_iff fun i => ?_
    induction i using fin5_cases
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_0_iff hB hf2_feas).mpr (by linarith)
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 1, pm1_half h12.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.1.1) heq
      simp only [clampPlayer, min_eq_left (by linarith : f₀.2.1.1 ≤ f₀.1)] at this
      linarith
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 2, pm2a_half h23.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h23.le, min_self _⟩
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 3, pm3b h54.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_self _, min_eq_left h54.le⟩
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_4_iff hB hf2_feas).mpr h54.le
  -- Helper: evaluate after first mover `1`
  have h_after1 :
      pessimisticMove 1 f₀ = (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, f₀.2.2.2.1, f₀.2.2.2.2) ∧
      nonBRPlayers B (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, f₀.2.2.2.1, f₀.2.2.2.2) =
        ({2, 3} : Finset (Fin 5)) := by
    have hf1_eq : pessimisticMove 1 f₀ =
        (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, f₀.2.2.2.1, f₀.2.2.2.2) :=
      pessimisticMove_1_E2 h12.le h32.le
    have hf1_feas : (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, f₀.2.2.2.1, f₀.2.2.2.2) ∈ feasibleSet B :=
      ⟨hfeas.1, ⟨by norm_num, by norm_num, by norm_num⟩, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2⟩
    refine ⟨hf1_eq, nonBRPlayers_eq_of_iff fun i => ?_⟩
    induction i using fin5_cases
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_0_iff hB hf1_feas).mpr h12.le
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 1, pm1 h12.le h32.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h12.le, min_eq_left h32.le⟩
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 2, pm2b h43_half]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.1.2) heq
      simp only [clampPlayer, min_eq_left (by linarith : f₀.2.2.1.2 ≤ f₀.2.2.2.1.1),
        min_eq_right h43.le] at this
      linarith
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 3, pm3a h34.le h54_25]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
      simp only [clampPlayer, min_eq_left (by linarith : f₀.2.2.2.1.2 ≤ f₀.2.2.2.2)] at this
      linarith
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_4_iff hB hf1_feas).mpr (by linarith)
  -- Helper: evaluate after first mover `3`
  have h_after3 :
      pessimisticMove 3 f₀ = (f₀.1, f₀.2.1, f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) ∧
      nonBRPlayers B (f₀.1, f₀.2.1, f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) = ({1, 2} : Finset (Fin 5)) := by
    have hf1_eq : pessimisticMove 3 f₀ = (f₀.1, f₀.2.1, f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) :=
      pessimisticMove_3_E4a h34.le h54_25
    have hf1_feas : (f₀.1, f₀.2.1, f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) ∈ feasibleSet B :=
      ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, ⟨by norm_num, by norm_num, by norm_num⟩, hfeas.2.2.2.2⟩
    refine ⟨hf1_eq, nonBRPlayers_eq_of_iff fun i => ?_⟩
    induction i using fin5_cases
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_0_iff hB hf1_feas).mpr (by linarith)
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 1, pm1 h12.le h32.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.1.1) heq
      simp only [clampPlayer, min_eq_left (by linarith : f₀.2.1.1 ≤ f₀.1)] at this
      linarith
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 2, pm2a_35 h23.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.1.2) heq
      simp only [clampPlayer, min_eq_right h34.le] at this
      norm_num at this
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf1_feas 3, pm3a h34.le h54_25]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h34.le, min_eq_left h54_25⟩
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_4_iff hB hf1_feas).mpr h54_25
  -- Helper: evaluate after moves `(3, 2)`
  have h_after32 :
      nonBRPlayers B (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (3 / 5, 2 / 5), f₀.2.2.2.2) = ({1, 3} : Finset (Fin 5)) := by
    have hf2_feas : (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (3 / 5, 2 / 5), f₀.2.2.2.2) ∈ feasibleSet B :=
      ⟨hfeas.1, hfeas.2.1, ⟨by norm_num, by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num, by norm_num⟩, hfeas.2.2.2.2⟩
    refine nonBRPlayers_eq_of_iff fun i => ?_
    induction i using fin5_cases
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_0_iff hB hf2_feas).mpr (by linarith)
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 1, pm1_half h12.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.1.1) heq
      simp only [clampPlayer, min_eq_left (by linarith : f₀.2.1.1 ≤ f₀.1)] at this
      linarith
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 2, pm2a_35 h23.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h23.le, min_eq_left (by norm_num)⟩
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf2_feas 3, pm3b h54.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
      simp only [clampPlayer, min_eq_left h54_25] at this
      norm_num at this
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_4_iff hB hf2_feas).mpr h54_25
  -- Helper: evaluate after moves `(3, 2, 1)`
  have h_after321 :
      nonBRPlayers B (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (3 / 5, 2 / 5), f₀.2.2.2.2) = ({2, 3} : Finset (Fin 5)) := by
    have hf3_feas : (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (3 / 5, 2 / 5), f₀.2.2.2.2) ∈ feasibleSet B :=
      ⟨hfeas.1, ⟨by norm_num, by norm_num, by norm_num⟩,
        ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩, hfeas.2.2.2.2⟩
    refine nonBRPlayers_eq_of_iff fun i => ?_
    induction i using fin5_cases
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_0_iff hB hf3_feas).mpr h12.le
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf3_feas 1, pm1_half h12.le]
      simp only [clampPlayer, Prod.mk.injEq, true_and, and_true]
      exact ⟨min_eq_left h12.le, min_eq_left (by norm_num)⟩
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf3_feas 2, pm2b_35]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.1.2) heq
      simp only [clampPlayer, min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5),
        min_eq_left (by norm_num : (3 / 5 : ℝ) ≤ 4 / 5)] at this
      norm_num at this
    · refine iff_of_true ?_ (by decide)
      rw [isBestResponse_iff_clamp_eq_pessimistic hB hf3_feas 3, pm3b h54.le]
      intro heq
      have := congr_arg (fun p : Profile => p.2.2.2.1.2) heq
      simp only [clampPlayer, min_eq_left h54_25] at this
      norm_num at this
    · refine iff_of_false (not_not.mpr ?_) (by decide)
      exact (isBestResponse_4_iff hB hf3_feas).mpr h54_25
  -- Evaluate all 9 leaves at `t = 4`
  have hL1 : ∀ ω ∈ L1,
      nonBRPlayers B (p1Trajectory B f₀ ω 4) = ∅ ∧
        realizedProfile (p1Trajectory B f₀ ω 4) = profileA := by
    intro ω ⟨h0, h1⟩
    have ht1 : p1Trajectory B f₀ ω 1 = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) := by
      change p1Step B f₀ (ω 0) = _
      rw [p1Step, hN0, h0]; dsimp only; exact h_after2.1
    have ht2 : p1Trajectory B f₀ ω 2 = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
      rw [ht1, p1Step, h_after2.2, h1]; dsimp only; exact pm3b h54.le
    have ht3 : p1Trajectory B f₀ ω 3 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 2) (ω 2) = _
      rw [ht2, p1Step, h_after23, pickFromNonempty_singleton]; dsimp only
      exact pm1_half h12.le
    have hstop3 := terminal_fDag hB h12.le hfeas.1.2 h54.le hfeas.2.2.2.2.2
    rw [← ht3] at hstop3
    rw [p1Trajectory_eq_of_empty_le hstop3.1 (by norm_num : 3 ≤ 4)]
    exact hstop3
  have hL2 : ∀ ω ∈ L2,
      nonBRPlayers B (p1Trajectory B f₀ ω 4) = ∅ ∧
        realizedProfile (p1Trajectory B f₀ ω 4) = profileA := by
    intro ω ⟨h0, h1, h2⟩
    have ht1 : p1Trajectory B f₀ ω 1 = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) := by
      change p1Step B f₀ (ω 0) = _
      rw [p1Step, hN0, h0]; dsimp only; exact h_after2.1
    have ht2 : p1Trajectory B f₀ ω 2 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
      rw [ht1, p1Step, h_after2.2, h1]; dsimp only; exact pm1_half h12.le
    have ht3 : p1Trajectory B f₀ ω 3 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 2) (ω 2) = _
      rw [ht2, p1Step, h_after21, h2]; dsimp only; exact pm3b h54.le
    have hstop3 := terminal_fDag hB h12.le hfeas.1.2 h54.le hfeas.2.2.2.2.2
    rw [← ht3] at hstop3
    rw [p1Trajectory_eq_of_empty_le hstop3.1 (by norm_num : 3 ≤ 4)]
    exact hstop3
  have hL3 : ∀ ω ∈ L3,
      nonBRPlayers B (p1Trajectory B f₀ ω 4) = ∅ ∧
        realizedProfile (p1Trajectory B f₀ ω 4) = profileB := by
    intro ω ⟨h0, h1, h2⟩
    have ht1 : p1Trajectory B f₀ ω 1 = (f₀.1, f₀.2.1, (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) := by
      change p1Step B f₀ (ω 0) = _
      rw [p1Step, hN0, h0]; dsimp only; exact h_after2.1
    have ht2 : p1Trajectory B f₀ ω 2 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), f₀.2.2.2.1, f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
      rw [ht1, p1Step, h_after2.2, h1]; dsimp only; exact pm1_half h12.le
    have ht3 : p1Trajectory B f₀ ω 3 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 5, 4 / 5), f₀.2.2.2.1, f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 2) (ω 2) = _
      rw [ht2, p1Step, h_after21, h2]; dsimp only
      rw [pm2b h43_half, min_eq_right h43.le]
    change nonBRPlayers B (p1Step B (p1Trajectory B f₀ ω 3) (ω 3)) = ∅ ∧
      realizedProfile (p1Step B (p1Trajectory B f₀ ω 3) (ω 3)) = profileB
    rw [ht3]
    exact (setL_step_to_B_from_3_15_45 hB h12 hfeas.1.2 hfeas.2.2.2.1.1 hfeas.2.2.2.1.2.1
      hfeas.2.2.2.1.2.2 h45_lt h54 hfeas.2.2.2.2.2).2 (ω 3)
  have hL4 : ∀ ω ∈ L4,
      nonBRPlayers B (p1Trajectory B f₀ ω 4) = ∅ ∧
        realizedProfile (p1Trajectory B f₀ ω 4) = profileB := by
    intro ω ⟨h0, h1⟩
    have ht1 : p1Trajectory B f₀ ω 1 =
        (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, f₀.2.2.2.1, f₀.2.2.2.2) := by
      change p1Step B f₀ (ω 0) = _
      rw [p1Step, hN0, h0]; dsimp only; exact h_after1.1
    have ht2 : p1Trajectory B f₀ ω 2 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 5, 4 / 5), f₀.2.2.2.1, f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
      rw [ht1, p1Step, h_after1.2, h1]; dsimp only
      rw [pm2b h43_half, min_eq_right h43.le]
    have hstop3 := (setL_step_to_B_from_3_15_45 hB h12 hfeas.1.2 hfeas.2.2.2.1.1 hfeas.2.2.2.1.2.1
      hfeas.2.2.2.1.2.2 h45_lt h54 hfeas.2.2.2.2.2).2 (ω 2)
    have ht3_eq : p1Trajectory B f₀ ω 3 =
        p1Step B (f₀.1, (4 / 5, 1 / 5), (1 / 5, 4 / 5), f₀.2.2.2.1, f₀.2.2.2.2) (ω 2) := by
      change p1Step B (p1Trajectory B f₀ ω 2) (ω 2) = _
      rw [ht2]
    rw [← ht3_eq] at hstop3
    rw [p1Trajectory_eq_of_empty_le hstop3.1 (by norm_num : 3 ≤ 4)]
    exact hstop3
  have hL5 : ∀ ω ∈ L5,
      nonBRPlayers B (p1Trajectory B f₀ ω 4) = ∅ ∧
        realizedProfile (p1Trajectory B f₀ ω 4) = profileB := by
    intro ω ⟨h0, h1⟩
    have ht1 : p1Trajectory B f₀ ω 1 =
        (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, f₀.2.2.2.1, f₀.2.2.2.2) := by
      change p1Step B f₀ (ω 0) = _
      rw [p1Step, hN0, h0]; dsimp only; exact h_after1.1
    have ht2 : p1Trajectory B f₀ ω 2 =
        (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
      rw [ht1, p1Step, h_after1.2, h1]; dsimp only; exact pm3a h34.le h54_25
    have hstop2 := terminal_fDdag hB h12.le hfeas.1.2 h32.le h34.le hfeas.2.2.1.2.2
      h54_25 hfeas.2.2.2.2.2
    rw [← ht2] at hstop2
    rw [p1Trajectory_eq_of_empty_le hstop2.1 (by norm_num : 2 ≤ 4)]
    exact hstop2
  have hL6 : ∀ ω ∈ L6,
      nonBRPlayers B (p1Trajectory B f₀ ω 4) = ∅ ∧
        realizedProfile (p1Trajectory B f₀ ω 4) = profileB := by
    intro ω ⟨h0, h1⟩
    have ht1 : p1Trajectory B f₀ ω 1 =
        (f₀.1, f₀.2.1, f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B f₀ (ω 0) = _
      rw [p1Step, hN0, h0]; dsimp only; exact h_after3.1
    have ht2 : p1Trajectory B f₀ ω 2 =
        (f₀.1, (4 / 5, 1 / 5), f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
      rw [ht1, p1Step, h_after3.2, h1]; dsimp only; exact pm1 h12.le h32.le
    have hstop2 := terminal_fDdag hB h12.le hfeas.1.2 h32.le h34.le hfeas.2.2.1.2.2
      h54_25 hfeas.2.2.2.2.2
    rw [← ht2] at hstop2
    rw [p1Trajectory_eq_of_empty_le hstop2.1 (by norm_num : 2 ≤ 4)]
    exact hstop2
  have hL7 : ∀ ω ∈ L7,
      nonBRPlayers B (p1Trajectory B f₀ ω 4) = ∅ ∧
        realizedProfile (p1Trajectory B f₀ ω 4) = profileA := by
    intro ω ⟨h0, h1, h2⟩
    have ht1 : p1Trajectory B f₀ ω 1 =
        (f₀.1, f₀.2.1, f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B f₀ (ω 0) = _
      rw [p1Step, hN0, h0]; dsimp only; exact h_after3.1
    have ht2 : p1Trajectory B f₀ ω 2 =
        (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
      rw [ht1, p1Step, h_after3.2, h1]; dsimp only; exact pm2a_35 h23.le
    have ht3 : p1Trajectory B f₀ ω 3 =
        (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 2) (ω 2) = _
      rw [ht2, p1Step, h_after32, h2]; dsimp only; exact pm3b h54.le
    have ht4 : p1Trajectory B f₀ ω 4 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 3) (ω 3) = _
      rw [ht3, p1Step, h_after23, pickFromNonempty_singleton]; dsimp only
      exact pm1_half h12.le
    rw [ht4]
    exact terminal_fDag hB h12.le hfeas.1.2 h54.le hfeas.2.2.2.2.2
  have hL8 : ∀ ω ∈ L8,
      nonBRPlayers B (p1Trajectory B f₀ ω 4) = ∅ ∧
        realizedProfile (p1Trajectory B f₀ ω 4) = profileB := by
    intro ω ⟨h0, h1, h2, h3⟩
    have ht1 : p1Trajectory B f₀ ω 1 =
        (f₀.1, f₀.2.1, f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B f₀ (ω 0) = _
      rw [p1Step, hN0, h0]; dsimp only; exact h_after3.1
    have ht2 : p1Trajectory B f₀ ω 2 =
        (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
      rw [ht1, p1Step, h_after3.2, h1]; dsimp only; exact pm2a_35 h23.le
    have ht3 : p1Trajectory B f₀ ω 3 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 2) (ω 2) = _
      rw [ht2, p1Step, h_after32, h2]; dsimp only; exact pm1_half h12.le
    have ht4 : p1Trajectory B f₀ ω 4 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 5, 3 / 5), (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 3) (ω 3) = _
      rw [ht3, p1Step, h_after321, h3]; dsimp only
      rw [pm2b_35, min_eq_left (by norm_num : (3 / 5 : ℝ) ≤ 4 / 5)]
    rw [ht4]
    exact terminal_fDdag hB h12.le hfeas.1.2 le_rfl le_rfl (by norm_num) h54_25 hfeas.2.2.2.2.2
  have hL9 : ∀ ω ∈ L9,
      nonBRPlayers B (p1Trajectory B f₀ ω 4) = ∅ ∧
        realizedProfile (p1Trajectory B f₀ ω 4) = profileA := by
    intro ω ⟨h0, h1, h2, h3⟩
    have ht1 : p1Trajectory B f₀ ω 1 =
        (f₀.1, f₀.2.1, f₀.2.2.1, (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B f₀ (ω 0) = _
      rw [p1Step, hN0, h0]; dsimp only; exact h_after3.1
    have ht2 : p1Trajectory B f₀ ω 2 =
        (f₀.1, f₀.2.1, (1 / 2, 1 / 2), (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 1) (ω 1) = _
      rw [ht1, p1Step, h_after3.2, h1]; dsimp only; exact pm2a_35 h23.le
    have ht3 : p1Trajectory B f₀ ω 3 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (3 / 5, 2 / 5), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 2) (ω 2) = _
      rw [ht2, p1Step, h_after32, h2]; dsimp only; exact pm1_half h12.le
    have ht4 : p1Trajectory B f₀ ω 4 =
        (f₀.1, (4 / 5, 1 / 5), (1 / 2, 1 / 2), (1 / 2, 1 / 2), f₀.2.2.2.2) := by
      change p1Step B (p1Trajectory B f₀ ω 3) (ω 3) = _
      rw [ht3, p1Step, h_after321, h3]; dsimp only; exact pm3b h54.le
    rw [ht4]
    exact terminal_fDag hB h12.le hfeas.1.2 h54.le hfeas.2.2.2.2.2
  -- Exhaustiveness of the 9 leaves
  have hexhaust : ∀ ω : ℕ → Fin 60,
      ω ∈ L1 ∨ ω ∈ L2 ∨ ω ∈ L3 ∨ ω ∈ L4 ∨ ω ∈ L5 ∨ ω ∈ L6 ∨ ω ∈ L7 ∨ ω ∈ L8 ∨ ω ∈ L9 := by
    intro ω
    obtain ⟨i0, hi0, h0⟩ := pickFromNonempty_mem (show ({1, 2, 3} : Finset (Fin 5)).Nonempty by decide) (ω 0)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi0
    rcases hi0 with rfl | rfl | rfl
    · obtain ⟨i1, hi1, h1⟩ := pickFromNonempty_mem (show ({2, 3} : Finset (Fin 5)).Nonempty by decide) (ω 1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
      rcases hi1 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1⟩))))
    · obtain ⟨i1, hi1, h1⟩ := pickFromNonempty_mem (show ({1, 3} : Finset (Fin 5)).Nonempty by decide) (ω 1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
      rcases hi1 with rfl | rfl
      · obtain ⟨i2, hi2, h2⟩ := pickFromNonempty_mem (show ({2, 3} : Finset (Fin 5)).Nonempty by decide) (ω 2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi2
        rcases hi2 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩))
        · exact Or.inr (Or.inl ⟨h0, h1, h2⟩)
      · exact Or.inl ⟨h0, h1⟩
    · obtain ⟨i1, hi1, h1⟩ := pickFromNonempty_mem (show ({1, 2} : Finset (Fin 5)).Nonempty by decide) (ω 1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
      rcases hi1 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1⟩)))))
      · obtain ⟨i2, hi2, h2⟩ := pickFromNonempty_mem (show ({1, 3} : Finset (Fin 5)).Nonempty by decide) (ω 2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi2
        rcases hi2 with rfl | rfl
        · obtain ⟨i3, hi3, h3⟩ := pickFromNonempty_mem (show ({2, 3} : Finset (Fin 5)).Nonempty by decide) (ω 3)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi3
          rcases hi3 with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩))))))
  -- Exact measures of the 9 leaves
  have hmL1 : p1CoinMeasure L1 = ENNReal.ofReal (1 / 6 : ℝ) := by
    have h := p1CoinMeasure_cyl2 (show (2 : Fin 5) ∈ ({1, 2, 3} : Finset (Fin 5)) by decide)
      (show (3 : Fin 5) ∈ ({1, 3} : Finset (Fin 5)) by decide)
    rw [show ({1, 2, 3} : Finset (Fin 5)).card = 3 by decide,
      show ({1, 3} : Finset (Fin 5)).card = 2 by decide] at h
    simp only [Nat.cast_ofNat] at h
    rw [show L1 = _ from rfl, h, inv_three_eq_ofReal,
      inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hmL2 : p1CoinMeasure L2 = ENNReal.ofReal (1 / 12 : ℝ) := by
    have h := p1CoinMeasure_cyl3 (show (2 : Fin 5) ∈ ({1, 2, 3} : Finset (Fin 5)) by decide)
      (show (1 : Fin 5) ∈ ({1, 3} : Finset (Fin 5)) by decide)
      (show (3 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) by decide)
    rw [show ({1, 2, 3} : Finset (Fin 5)).card = 3 by decide,
      show ({1, 3} : Finset (Fin 5)).card = 2 by decide,
      show ({2, 3} : Finset (Fin 5)).card = 2 by decide] at h
    simp only [Nat.cast_ofNat] at h
    rw [show L2 = _ from rfl, h, inv_three_eq_ofReal,
      inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hmL3 : p1CoinMeasure L3 = ENNReal.ofReal (1 / 12 : ℝ) := by
    have h := p1CoinMeasure_cyl3 (show (2 : Fin 5) ∈ ({1, 2, 3} : Finset (Fin 5)) by decide)
      (show (1 : Fin 5) ∈ ({1, 3} : Finset (Fin 5)) by decide)
      (show (2 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) by decide)
    rw [show ({1, 2, 3} : Finset (Fin 5)).card = 3 by decide,
      show ({1, 3} : Finset (Fin 5)).card = 2 by decide,
      show ({2, 3} : Finset (Fin 5)).card = 2 by decide] at h
    simp only [Nat.cast_ofNat] at h
    rw [show L3 = _ from rfl, h, inv_three_eq_ofReal,
      inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hmL4 : p1CoinMeasure L4 = ENNReal.ofReal (1 / 6 : ℝ) := by
    have h := p1CoinMeasure_cyl2 (show (1 : Fin 5) ∈ ({1, 2, 3} : Finset (Fin 5)) by decide)
      (show (2 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) by decide)
    rw [show ({1, 2, 3} : Finset (Fin 5)).card = 3 by decide,
      show ({2, 3} : Finset (Fin 5)).card = 2 by decide] at h
    simp only [Nat.cast_ofNat] at h
    rw [show L4 = _ from rfl, h, inv_three_eq_ofReal,
      inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hmL5 : p1CoinMeasure L5 = ENNReal.ofReal (1 / 6 : ℝ) := by
    have h := p1CoinMeasure_cyl2 (show (1 : Fin 5) ∈ ({1, 2, 3} : Finset (Fin 5)) by decide)
      (show (3 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) by decide)
    rw [show ({1, 2, 3} : Finset (Fin 5)).card = 3 by decide,
      show ({2, 3} : Finset (Fin 5)).card = 2 by decide] at h
    simp only [Nat.cast_ofNat] at h
    rw [show L5 = _ from rfl, h, inv_three_eq_ofReal,
      inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hmL6 : p1CoinMeasure L6 = ENNReal.ofReal (1 / 6 : ℝ) := by
    have h := p1CoinMeasure_cyl2 (show (3 : Fin 5) ∈ ({1, 2, 3} : Finset (Fin 5)) by decide)
      (show (1 : Fin 5) ∈ ({1, 2} : Finset (Fin 5)) by decide)
    rw [show ({1, 2, 3} : Finset (Fin 5)).card = 3 by decide,
      show ({1, 2} : Finset (Fin 5)).card = 2 by decide] at h
    simp only [Nat.cast_ofNat] at h
    rw [show L6 = _ from rfl, h, inv_three_eq_ofReal,
      inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hmL7 : p1CoinMeasure L7 = ENNReal.ofReal (1 / 12 : ℝ) := by
    have h := p1CoinMeasure_cyl3 (show (3 : Fin 5) ∈ ({1, 2, 3} : Finset (Fin 5)) by decide)
      (show (2 : Fin 5) ∈ ({1, 2} : Finset (Fin 5)) by decide)
      (show (3 : Fin 5) ∈ ({1, 3} : Finset (Fin 5)) by decide)
    rw [show ({1, 2, 3} : Finset (Fin 5)).card = 3 by decide,
      show ({1, 2} : Finset (Fin 5)).card = 2 by decide,
      show ({1, 3} : Finset (Fin 5)).card = 2 by decide] at h
    simp only [Nat.cast_ofNat] at h
    rw [show L7 = _ from rfl, h, inv_three_eq_ofReal,
      inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hmL8 : p1CoinMeasure L8 = ENNReal.ofReal (1 / 24 : ℝ) := by
    have h := p1CoinMeasure_cyl4 (show (3 : Fin 5) ∈ ({1, 2, 3} : Finset (Fin 5)) by decide)
      (show (2 : Fin 5) ∈ ({1, 2} : Finset (Fin 5)) by decide)
      (show (1 : Fin 5) ∈ ({1, 3} : Finset (Fin 5)) by decide)
      (show (2 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) by decide)
    rw [show ({1, 2, 3} : Finset (Fin 5)).card = 3 by decide,
      show ({1, 2} : Finset (Fin 5)).card = 2 by decide,
      show ({1, 3} : Finset (Fin 5)).card = 2 by decide,
      show ({2, 3} : Finset (Fin 5)).card = 2 by decide] at h
    simp only [Nat.cast_ofNat] at h
    rw [show L8 = _ from rfl, h, inv_three_eq_ofReal,
      inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hmL9 : p1CoinMeasure L9 = ENNReal.ofReal (1 / 24 : ℝ) := by
    have h := p1CoinMeasure_cyl4 (show (3 : Fin 5) ∈ ({1, 2, 3} : Finset (Fin 5)) by decide)
      (show (2 : Fin 5) ∈ ({1, 2} : Finset (Fin 5)) by decide)
      (show (1 : Fin 5) ∈ ({1, 3} : Finset (Fin 5)) by decide)
      (show (3 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)) by decide)
    rw [show ({1, 2, 3} : Finset (Fin 5)).card = 3 by decide,
      show ({1, 2} : Finset (Fin 5)).card = 2 by decide,
      show ({1, 3} : Finset (Fin 5)).card = 2 by decide,
      show ({2, 3} : Finset (Fin 5)).card = 2 by decide] at h
    simp only [Nat.cast_ofNat] at h
    rw [show L9 = _ from rfl, h, inv_three_eq_ofReal,
      inv_two_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  -- Measurability of the leaf sets needed for `measure_union`
  have mL2 : MeasurableSet L2 :=
    measurableSet_p1_cyl3 (fun k => pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) k = some 2)
      (fun k => pickFromNonempty ({1, 3} : Finset (Fin 5)) k = some 1)
      (fun k => pickFromNonempty ({2, 3} : Finset (Fin 5)) k = some 3)
  have mL4 : MeasurableSet L4 :=
    measurableSet_p1_cyl2 (fun k => pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) k = some 1)
      (fun k => pickFromNonempty ({2, 3} : Finset (Fin 5)) k = some 2)
  have mL5 : MeasurableSet L5 :=
    measurableSet_p1_cyl2 (fun k => pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) k = some 1)
      (fun k => pickFromNonempty ({2, 3} : Finset (Fin 5)) k = some 3)
  have mL6 : MeasurableSet L6 :=
    measurableSet_p1_cyl2 (fun k => pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) k = some 3)
      (fun k => pickFromNonempty ({1, 2} : Finset (Fin 5)) k = some 1)
  have mL7 : MeasurableSet L7 :=
    measurableSet_p1_cyl3 (fun k => pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) k = some 3)
      (fun k => pickFromNonempty ({1, 2} : Finset (Fin 5)) k = some 2)
      (fun k => pickFromNonempty ({1, 3} : Finset (Fin 5)) k = some 3)
  have mL8 : MeasurableSet L8 :=
    measurableSet_p1_cyl4 (fun k => pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) k = some 3)
      (fun k => pickFromNonempty ({1, 2} : Finset (Fin 5)) k = some 2)
      (fun k => pickFromNonempty ({1, 3} : Finset (Fin 5)) k = some 1)
      (fun k => pickFromNonempty ({2, 3} : Finset (Fin 5)) k = some 2)
  have mL9 : MeasurableSet L9 :=
    measurableSet_p1_cyl4 (fun k => pickFromNonempty ({1, 2, 3} : Finset (Fin 5)) k = some 3)
      (fun k => pickFromNonempty ({1, 2} : Finset (Fin 5)) k = some 2)
      (fun k => pickFromNonempty ({1, 3} : Finset (Fin 5)) k = some 1)
      (fun k => pickFromNonempty ({2, 3} : Finset (Fin 5)) k = some 3)
  refine ⟨?_, ?_, ?_⟩
  · -- Every ω stops by t = 4
    intro ω
    rcases hexhaust ω with h | h | h | h | h | h | h | h | h
    · exact (hL1 ω h).1
    · exact (hL2 ω h).1
    · exact (hL3 ω h).1
    · exact (hL4 ω h).1
    · exact (hL5 ω h).1
    · exact (hL6 ω h).1
    · exact (hL7 ω h).1
    · exact (hL8 ω h).1
    · exact (hL9 ω h).1
  · -- Exact probability 3/8 for A
    have hsetA : { ω : ℕ → Fin 60 | realizedProfile (p1Trajectory B f₀ ω 4) = profileA } =
        ((L1 ∪ L2) ∪ L7) ∪ L9 := by
      ext ω
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · intro hA
        rcases hexhaust ω with h | h | h | h | h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact absurd (hA.symm.trans (hL3 ω h).2) profileA_ne_profileB
        · exact absurd (hA.symm.trans (hL4 ω h).2) profileA_ne_profileB
        · exact absurd (hA.symm.trans (hL5 ω h).2) profileA_ne_profileB
        · exact absurd (hA.symm.trans (hL6 ω h).2) profileA_ne_profileB
        · exact Or.inl (Or.inr h)
        · exact absurd (hA.symm.trans (hL8 ω h).2) profileA_ne_profileB
        · exact Or.inr h
      · rintro (((h | h) | h) | h)
        · exact (hL1 ω h).2
        · exact (hL2 ω h).2
        · exact (hL7 ω h).2
        · exact (hL9 ω h).2
    rw [hsetA]
    have hd12 : Disjoint L1 L2 := by
      rw [Set.disjoint_left]; intro ω h1 h2
      exact absurd (h1.2.symm.trans h2.2.1) (by decide)
    have hd12_7 : Disjoint (L1 ∪ L2) L7 := by
      rw [Set.disjoint_left]; rintro ω (h1 | h2) h7
      · exact absurd (h1.1.symm.trans h7.1) (by decide)
      · exact absurd (h2.1.symm.trans h7.1) (by decide)
    have hd127_9 : Disjoint ((L1 ∪ L2) ∪ L7) L9 := by
      rw [Set.disjoint_left]; rintro ω ((h1 | h2) | h7) h9
      · exact absurd (h1.1.symm.trans h9.1) (by decide)
      · exact absurd (h2.1.symm.trans h9.1) (by decide)
      · exact absurd (h7.2.2.symm.trans h9.2.2.1) (by decide)
    rw [measure_union hd127_9 mL9, measure_union hd12_7 mL7, measure_union hd12 mL2,
      hmL1, hmL2, hmL7, hmL9, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  · -- Exact probability 5/8 for B*
    have hsetB : { ω : ℕ → Fin 60 | realizedProfile (p1Trajectory B f₀ ω 4) = profileB } =
        (((L3 ∪ L4) ∪ L5) ∪ L6) ∪ L8 := by
      ext ω
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · intro hB'
        rcases hexhaust ω with h | h | h | h | h | h | h | h | h
        · exact absurd ((hL1 ω h).2.symm.trans hB') profileA_ne_profileB
        · exact absurd ((hL2 ω h).2.symm.trans hB') profileA_ne_profileB
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact absurd ((hL7 ω h).2.symm.trans hB') profileA_ne_profileB
        · exact Or.inr h
        · exact absurd ((hL9 ω h).2.symm.trans hB') profileA_ne_profileB
      · rintro ((((h | h) | h) | h) | h)
        · exact (hL3 ω h).2
        · exact (hL4 ω h).2
        · exact (hL5 ω h).2
        · exact (hL6 ω h).2
        · exact (hL8 ω h).2
    rw [hsetB]
    have hd34 : Disjoint L3 L4 := by
      rw [Set.disjoint_left]; intro ω h3 h4
      exact absurd (h3.1.symm.trans h4.1) (by decide)
    have hd34_5 : Disjoint (L3 ∪ L4) L5 := by
      rw [Set.disjoint_left]; rintro ω (h3 | h4) h5
      · exact absurd (h3.1.symm.trans h5.1) (by decide)
      · exact absurd (h4.2.symm.trans h5.2) (by decide)
    have hd345_6 : Disjoint ((L3 ∪ L4) ∪ L5) L6 := by
      rw [Set.disjoint_left]; rintro ω ((h3 | h4) | h5) h6
      · exact absurd (h3.1.symm.trans h6.1) (by decide)
      · exact absurd (h4.1.symm.trans h6.1) (by decide)
      · exact absurd (h5.1.symm.trans h6.1) (by decide)
    have hd3456_8 : Disjoint (((L3 ∪ L4) ∪ L5) ∪ L6) L8 := by
      rw [Set.disjoint_left]; rintro ω (((h3 | h4) | h5) | h6) h8
      · exact absurd (h3.1.symm.trans h8.1) (by decide)
      · exact absurd (h4.1.symm.trans h8.1) (by decide)
      · exact absurd (h5.1.symm.trans h8.1) (by decide)
      · exact absurd (h6.2.symm.trans h8.2.1) (by decide)
    rw [measure_union hd3456_8 mL8, measure_union hd345_6 mL6, measure_union hd34_5 mL5,
      measure_union hd34 mL4, hmL3, hmL4, hmL5, hmL6, hmL8,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num

end ResourceAllocGame

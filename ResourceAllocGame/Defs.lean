/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Connected.PathConnected

/-! # Core Definitions for `ResourceAllocGame` (Matching `Challenge.lean` Byte-for-Byte) -/

@[expose] public section

open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set Filter

namespace ResourceAllocGame

/-- Common piecewise quadratic-linear utility `u(x) = 2x - x²/2` on `x ≤ 1`,
extended linearly as `x + 1/2` for `x > 1`. -/
noncomputable def util (x : ℝ) : ℝ :=
  if x ≤ 1 then 2 * x - x ^ 2 / 2 else x + 1 / 2

/-- Strategy profile on the 5-vertex path `1 — 2 — 3 — 4 — 5`, ordered by player:
`(f₁₂, (f₂₁, f₂₃), (f₃₂, f₃₄), (f₄₃, f₄₅), f₅₄)`. -/
abbrev Profile : Type := ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × ℝ

/-- Two-dimensional unit simplex `Δ = {(x, y) ∈ ℝ² : x ≥ 0, y ≥ 0, x + y ≤ 1}`. -/
def simplex2 : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 }

/-- Feasible strategy profile space `F = [0, B] × Δ × Δ × Δ × [0, B]` for game `G_B`. -/
def feasibleSet (B : ℝ) : Set Profile :=
  Icc 0 B ×ˢ (simplex2 ×ˢ (simplex2 ×ˢ (simplex2 ×ˢ Icc 0 B)))

/-- Realized edge-frequency tuple `(z₁₂, z₂₃, z₃₄, z₄₅)` where `z_{ij} = min f_{ij} f_{ji}`. -/
def realizedProfile (f : Profile) : ℝ × ℝ × ℝ × ℝ :=
  (min f.1 f.2.1.1, min f.2.1.2 f.2.2.1.1,
   min f.2.2.1.2 f.2.2.2.1.1, min f.2.2.2.1.2 f.2.2.2.2)

/-- Target realized equilibrium profile `A = (4/5, 1/5, 1/2, 1/2)`. -/
noncomputable def profileA : ℝ × ℝ × ℝ × ℝ := (4 / 5, 1 / 5, 1 / 2, 1 / 2)

/-- Target realized equilibrium profile `B* = (4/5, 1/5, 3/5, 2/5)`. -/
noncomputable def profileB : ℝ × ℝ × ℝ × ℝ := (4 / 5, 1 / 5, 3 / 5, 2 / 5)

/-- Player `i`'s utility `u_i(f) = ∑_{j ∈ N_i} w_{ij} u(f*_{ij})` in `G_B`
(players `1, 2, 3, 4, 5` are indexed by `0, 1, 2, 3, 4 : Fin 5`). -/
noncomputable def playerUtil (i : Fin 5) (f : Profile) : ℝ :=
  let z := realizedProfile f
  match i with
  | ⟨0, _⟩ => util z.1
  | ⟨1, _⟩ => (3 / 5 : ℝ) * util z.1 + (2 / 5 : ℝ) * util z.2.1
  | ⟨2, _⟩ => (1 / 2 : ℝ) * util z.2.1 + (1 / 2 : ℝ) * util z.2.2.1
  | ⟨3, _⟩ => (8 / 15 : ℝ) * util z.2.2.1 + (7 / 15 : ℝ) * util z.2.2.2
  | ⟨4, _⟩ => util z.2.2.2

/-- Total social welfare `SW(f) = ∑_{i ∈ V} u_i(f)`. -/
noncomputable def socialWelfare (f : Profile) : ℝ := ∑ i : Fin 5, playerUtil i f

/-- Predicate stating that all players other than `i` play identically in `f` and `f'`. -/
def SameOtherPlayers (i : Fin 5) (f f' : Profile) : Prop :=
  match i with
  | ⟨0, _⟩ => f'.2 = f.2
  | ⟨1, _⟩ => f'.1 = f.1 ∧ f'.2.2 = f.2.2
  | ⟨2, _⟩ => f'.1 = f.1 ∧ f'.2.1 = f.2.1 ∧ f'.2.2.2 = f.2.2.2
  | ⟨3, _⟩ => f'.1 = f.1 ∧ f'.2.1 = f.2.1 ∧ f'.2.2.1 = f.2.2.1 ∧ f'.2.2.2.2 = f.2.2.2.2
  | ⟨4, _⟩ => f'.1 = f.1 ∧ f'.2.1 = f.2.1 ∧ f'.2.2.1 = f.2.2.1 ∧ f'.2.2.2.1 = f.2.2.2.1

/-- Predicate stating that player `i`'s proposals in `f'` are capped by neighbors' proposals in `f`. -/
def CappedByNeighbors (i : Fin 5) (f f' : Profile) : Prop :=
  match i with
  | ⟨0, _⟩ => f'.1 ≤ f.2.1.1
  | ⟨1, _⟩ => f'.2.1.1 ≤ f.1 ∧ f'.2.1.2 ≤ f.2.2.1.1
  | ⟨2, _⟩ => f'.2.2.1.1 ≤ f.2.1.2 ∧ f'.2.2.1.2 ≤ f.2.2.2.1.1
  | ⟨3, _⟩ => f'.2.2.2.1.1 ≤ f.2.2.1.2 ∧ f'.2.2.2.1.2 ≤ f.2.2.2.2
  | ⟨4, _⟩ => f'.2.2.2.2 ≤ f.2.2.2.1.2

/-- Replaces player `i`'s proposal vector by her realized vector `(min f_{ij} f_{ji})_{j ∈ N_i}`. -/
def clampPlayer (i : Fin 5) (f : Profile) : Profile :=
  match i with
  | ⟨0, _⟩ => (min f.1 f.2.1.1, f.2)
  | ⟨1, _⟩ => (f.1, (min f.2.1.1 f.1, min f.2.1.2 f.2.2.1.1), f.2.2)
  | ⟨2, _⟩ => (f.1, f.2.1, (min f.2.2.1.1 f.2.1.2, min f.2.2.1.2 f.2.2.2.1.1), f.2.2.2)
  | ⟨3, _⟩ => (f.1, f.2.1, f.2.2.1,
      (min f.2.2.2.1.1 f.2.2.1.2, min f.2.2.2.1.2 f.2.2.2.2), f.2.2.2.2)
  | ⟨4, _⟩ => (f.1, f.2.1, f.2.2.1, f.2.2.2.1, min f.2.2.2.2 f.2.2.2.1.2)

/-- Player `i` plays a best response at `f` in `G_B`. -/
def IsBestResponse (B : ℝ) (i : Fin 5) (f : Profile) : Prop :=
  f ∈ feasibleSet B ∧
    ∀ f' ∈ feasibleSet B, SameOtherPlayers i f f' → playerUtil i f' ≤ playerUtil i f

/-- Set `NE` of Nash equilibria of `G_B`. -/
def nashEquilibria (B : ℝ) : Set Profile :=
  { f : Profile | f ∈ feasibleSet B ∧ ∀ i : Fin 5, IsBestResponse B i f }

/-- Pessimistic best-response update replacing player `i`'s strategy by the unique
realized-vector maximizer `x^i(f)` (zero slack spent on neighbors). -/
noncomputable def pessimisticMove (i : Fin 5) (f : Profile) : Profile :=
  match i with
  | ⟨0, _⟩ => (f.2.1.1, f.2)
  | ⟨1, _⟩ =>
      (f.1,
        (min f.1 (max (4 / 5 : ℝ) (1 - f.2.2.1.1)),
         min f.2.2.1.1 (max (1 / 5 : ℝ) (1 - f.1))),
        f.2.2)
  | ⟨2, _⟩ =>
      (f.1, f.2.1,
        (min f.2.1.2 (max (1 / 2 : ℝ) (1 - f.2.2.2.1.1)),
         min f.2.2.2.1.1 (max (1 / 2 : ℝ) (1 - f.2.1.2))),
        f.2.2.2)
  | ⟨3, _⟩ =>
      (f.1, f.2.1, f.2.2.1,
        (min f.2.2.1.2 (max (3 / 5 : ℝ) (1 - f.2.2.2.2)),
         min f.2.2.2.2 (max (2 / 5 : ℝ) (1 - f.2.2.1.2))),
        f.2.2.2.2)
  | ⟨4, _⟩ => (f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.1.2)

/-- Set `N(f)` of players not at a best response at profile `f` in `G_B`. -/
noncomputable def nonBRPlayers (B : ℝ) (f : Profile) : Finset (Fin 5) :=
  open scoped Classical in
  Finset.univ.filter (fun i : Fin 5 => ¬ IsBestResponse B i f)

/-- Uniform mover selector from any nonempty `S ⊆ Fin 5` driven by `k : Fin 60`
(`|S| ∈ {1, 2, 3, 4, 5}` divides `60 = lcm(1, 2, 3, 4, 5)`). -/
def pickFromNonempty (S : Finset (Fin 5)) (k : Fin 60) : Option (Fin 5) :=
  if h : 0 < S.card then
    some (S.orderEmbOfFin rfl ⟨k.val % S.card, Nat.mod_lt _ h⟩)
  else
    none

/-- Single round of Protocol P1: stops if `nonBRPlayers B f = ∅`, else updates the
selected non-best-responding player via `pessimisticMove`. -/
noncomputable def p1Step (B : ℝ) (f : Profile) (k : Fin 60) : Profile :=
  match pickFromNonempty (nonBRPlayers B f) k with
  | none => f
  | some i => pessimisticMove i f

/-- Protocol P1 trajectory `(f(t))_{t ∈ ℕ}` from initial profile `f₀` and i.i.d. uniform coins `ω`. -/
noncomputable def p1Trajectory (B : ℝ) (f₀ : Profile) (ω : ℕ → Fin 60) : ℕ → Profile
  | 0 => f₀
  | t + 1 => p1Step B (p1Trajectory B f₀ ω t) (ω t)

/-- Protocol P2 trajectory `(f(t))_{t ∈ ℕ}` from initial profile `f₀` and i.i.d. uniform players `σ`. -/
noncomputable def p2Trajectory (f₀ : Profile) (σ : ℕ → Fin 5) : ℕ → Profile
  | 0 => f₀
  | t + 1 => pessimisticMove (σ t) (p2Trajectory f₀ σ t)

/-- Product probability measure of i.i.d. uniform `Fin 60` draws for Protocol P1. -/
noncomputable def p1CoinMeasure : Measure (ℕ → Fin 60) :=
  Measure.infinitePi (fun _ : ℕ => ((60 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 60))))

/-- Product probability measure of i.i.d. uniform `Fin 5` draws for Protocol P2. -/
noncomputable def p2CoinMeasure : Measure (ℕ → Fin 5) :=
  Measure.infinitePi (fun _ : ℕ => ((5 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 5))))

/-- Open subset `I_A ⊆ F`: `f₂₃ > 1/2, f₄₃ > 1/2, f₃₂ + f₃₄ < 1, f₅₄ > 1/2, f₁₂ > 4/5`. -/
def setIA (B : ℝ) : Set Profile :=
  { f ∈ feasibleSet B |
    (1 / 2 : ℝ) < f.2.1.2 ∧ (1 / 2 : ℝ) < f.2.2.2.1.1 ∧
    f.2.2.1.1 + f.2.2.1.2 < 1 ∧ (1 / 2 : ℝ) < f.2.2.2.2 ∧ (4 / 5 : ℝ) < f.1 }

/-- Open subset `I_B ⊆ F`: `f₃₂ > 1/5, f₃₄ > 3/5, f₂₁ < 4/5, f₁₂ > 4/5, f₄₅ < 2/5, f₅₄ > 2/5`. -/
def setIB (B : ℝ) : Set Profile :=
  { f ∈ feasibleSet B |
    (1 / 5 : ℝ) < f.2.2.1.1 ∧ (3 / 5 : ℝ) < f.2.2.1.2 ∧
    f.2.1.1 < (4 / 5 : ℝ) ∧ (4 / 5 : ℝ) < f.1 ∧
    f.2.2.2.1.2 < (2 / 5 : ℝ) ∧ (2 / 5 : ℝ) < f.2.2.2.2 }

/-- Open subset `L ⊆ F`: `f₂₃ > 1/2, f₃₂ > 1/5, f₃₄ > 3/5, f₄₃ > 4/5, f₁₂ > 4/5, f₅₄ > 1/2`. -/
def setL (B : ℝ) : Set Profile :=
  { f ∈ feasibleSet B |
    (1 / 2 : ℝ) < f.2.1.2 ∧ (1 / 5 : ℝ) < f.2.2.1.1 ∧
    (3 / 5 : ℝ) < f.2.2.1.2 ∧ (4 / 5 : ℝ) < f.2.2.2.1.1 ∧
    (4 / 5 : ℝ) < f.1 ∧ (1 / 2 : ℝ) < f.2.2.2.2 }

/-- Full-support initial law on `F`: supported on `feasibleSet B` and giving positive mass
to every non-empty relatively open subset of `feasibleSet B`. -/
def HasFullSupportOn (B : ℝ) (μ : Measure Profile) : Prop :=
  μ (feasibleSet B)ᶜ = 0 ∧
    ∀ U : Set Profile, IsOpen U → (U ∩ feasibleSet B).Nonempty → 0 < μ (U ∩ feasibleSet B)

/-- Uniform initial proposal law `μ_unif` on `F = [0, B] × Δ × Δ × Δ × [0, B]`
(independent players, each uniform on her feasible strategy set). -/
noncomputable def uniformInitLaw (B : ℝ) : Measure Profile :=
  let leaf : Measure ℝ := (ENNReal.ofReal B)⁻¹ • volume.restrict (Icc 0 B)
  let mid : Measure (ℝ × ℝ) :=
    (ENNReal.ofReal (1 / 2 : ℝ))⁻¹ • (volume.prod volume).restrict simplex2
  leaf.prod (mid.prod (mid.prod (mid.prod leaf)))

/-- Khinchin unimodality: there exists `m ∈ ℝ` such that `F_ν(x) = ν((-∞, x])` is convex
on `(-∞, m)` and concave on `(m, ∞)`. -/
def IsUnimodal (ν : Measure ℝ) : Prop :=
  ∃ m : ℝ, ConvexOn ℝ (Iio m) (fun x : ℝ => (ν (Iic x)).toReal) ∧
           ConcaveOn ℝ (Ioi m) (fun x : ℝ => (ν (Iic x)).toReal)

/-- Partition of `ℝ` into pairwise disjoint order-connected cells (intervals) of diameter `≤ δ`. -/
def IsIntervalPartition (P : Set (Set ℝ)) (δ : ℝ) : Prop :=
  (∀ C ∈ P, OrdConnected C) ∧
  P.PairwiseDisjoint id ∧
  ⋃₀ P = univ ∧
  ∀ C ∈ P, ∀ x ∈ C, ∀ y ∈ C, |x - y| ≤ δ

end ResourceAllocGame

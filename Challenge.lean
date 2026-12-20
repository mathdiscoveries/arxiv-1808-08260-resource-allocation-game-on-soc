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

/-! # Challenge: Connected Nash Equilibria and Non-Unimodal Best-Response Limit Welfare -/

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
  sorry

/-- Claim C1: the Nash-equilibrium set `NE` of `G_B` is path-connected. -/
theorem nashEquilibria_isPathConnected (B : ℝ) (hB : 1 ≤ B) :
    IsPathConnected (nashEquilibria B) := by
  sorry

/-- Claim C2: there exist Nash equilibria of `G_B` realizing `A = (4/5, 1/5, 1/2, 1/2)` and
`B* = (4/5, 1/5, 3/5, 2/5)` with `SW(A) = 1831/400`, `SW(B*) = 9/2`, and difference `31/400`. -/
theorem two_equilibria_distinct_welfare (B : ℝ) (hB : 1 ≤ B) :
    (∃ fA ∈ nashEquilibria B, realizedProfile fA = profileA ∧ socialWelfare fA = 1831 / 400) ∧
    (∃ fB ∈ nashEquilibria B, realizedProfile fB = profileB ∧ socialWelfare fB = 9 / 2) ∧
    (1831 / 400 : ℝ) - (9 / 2 : ℝ) = 31 / 400 ∧
    (1831 / 400 : ℝ) ≠ (9 / 2 : ℝ) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end ResourceAllocGame

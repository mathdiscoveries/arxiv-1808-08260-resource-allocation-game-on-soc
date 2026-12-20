/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ResourceAllocGame.Defs
public import ResourceAllocGame.BestResponse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Path-Connectedness of Nash Equilibria (Claim C1) and Equilibria `A`, `B*` (Claim C2)

Proves:
- Every matched feasible profile is a Nash equilibrium.
- Every Nash equilibrium `f` connects linearly inside `NE` to `matchedOf f`, which connects
  linearly inside `M ⊆ NE` to `zeroProfile`, yielding `IsPathConnected (nashEquilibria B)` (C1).
- Existence of Nash equilibria realizing `A` and `B*` with `SW(A) = 1831/400`, `SW(B*) = 9/2`,
  and `SW(A) - SW(B*) = 31/400` (C2), proved using the matched proposal profiles
  `profileAFull` and `profileBFull` as witnesses.
-/

@[expose] public section

open scoped Topology
open Set

namespace ResourceAllocGame

/-- Zero strategy profile `(0, (0, 0), (0, 0), (0, 0), 0)`. -/
def zeroProfile : Profile := (0, (0, 0), (0, 0), (0, 0), 0)

/-- Matched-profile predicate: `f_{ij} = f_{ji}` on every edge of the 5-vertex path. -/
def IsMatched (f : Profile) : Prop :=
  f.1 = f.2.1.1 ∧ f.2.1.2 = f.2.2.1.1 ∧ f.2.2.1.2 = f.2.2.2.1.1 ∧ f.2.2.2.1.2 = f.2.2.2.2

/-- Projection `m(f)` setting both sides of every edge to its realized frequency `f*_{ij}`. -/
def matchedOf (f : Profile) : Profile :=
  let z := realizedProfile f
  (z.1, (z.1, z.2.1), (z.2.1, z.2.2.1), (z.2.2.1, z.2.2.2), z.2.2.2)

/-- Coordinatewise convex combination `(1 - t) f + t g` in `Profile`. -/
def convexCombo (t : ℝ) (f g : Profile) : Profile :=
  ((1 - t) * f.1 + t * g.1,
   ((1 - t) * f.2.1.1 + t * g.2.1.1, (1 - t) * f.2.1.2 + t * g.2.1.2),
   ((1 - t) * f.2.2.1.1 + t * g.2.2.1.1, (1 - t) * f.2.2.1.2 + t * g.2.2.1.2),
   ((1 - t) * f.2.2.2.1.1 + t * g.2.2.2.1.1, (1 - t) * f.2.2.2.1.2 + t * g.2.2.2.1.2),
   (1 - t) * f.2.2.2.2 + t * g.2.2.2.2)

/-- Matched proposal profile used as a library proof witness for C2 realizing `A = (4/5, 1/5, 1/2, 1/2)`. -/
noncomputable def profileAFull : Profile :=
  (4 / 5, (4 / 5, 1 / 5), (1 / 5, 1 / 2), (1 / 2, 1 / 2), 1 / 2)

/-- Matched proposal profile used as a library proof witness for C2 realizing `B* = (4/5, 1/5, 3/5, 2/5)`. -/
noncomputable def profileBFull : Profile :=
  (4 / 5, (4 / 5, 1 / 5), (1 / 5, 3 / 5), (3 / 5, 2 / 5), 2 / 5)

lemma continuous_convexCombo (f g : Profile) : Continuous (fun t : ℝ => convexCombo t f g) := by
  unfold convexCombo
  have lin : ∀ a b : ℝ, Continuous (fun t : ℝ => (1 - t) * a + t * b) := fun a b =>
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  exact (lin _ _).prodMk
    (((lin _ _).prodMk (lin _ _)).prodMk
      (((lin _ _).prodMk (lin _ _)).prodMk
        (((lin _ _).prodMk (lin _ _)).prodMk (lin _ _))))

lemma convexCombo_zero (f g : Profile) : convexCombo 0 f g = f := by
  rcases f with ⟨f1, ⟨f21, f22⟩, ⟨f31, f32⟩, ⟨f41, f42⟩, f5⟩
  rcases g with ⟨g1, ⟨g21, g22⟩, ⟨g31, g32⟩, ⟨g41, g42⟩, g5⟩
  simp [convexCombo]

lemma convexCombo_one (f g : Profile) : convexCombo 1 f g = g := by
  rcases f with ⟨f1, ⟨f21, f22⟩, ⟨f31, f32⟩, ⟨f41, f42⟩, f5⟩
  rcases g with ⟨g1, ⟨g21, g22⟩, ⟨g31, g32⟩, ⟨g41, g42⟩, g5⟩
  simp [convexCombo]

lemma convexCombo_mem_feasible {B t : ℝ} {f g : Profile}
    (hf : f ∈ feasibleSet B) (hg : g ∈ feasibleSet B) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    convexCombo t f g ∈ feasibleSet B := by
  rcases hf with ⟨⟨f1l, f1u⟩, ⟨f21, f22, f2s⟩, ⟨f31, f32, f3s⟩, ⟨f41, f42, f4s⟩, ⟨f5l, f5u⟩⟩
  rcases hg with ⟨⟨g1l, g1u⟩, ⟨g21, g22, g2s⟩, ⟨g31, g32, g3s⟩, ⟨g41, g42, g4s⟩, ⟨g5l, g5u⟩⟩
  have h1t : 0 ≤ 1 - t := by linarith
  have hcv0 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ (1 - t) * a + t * b := fun ha hb =>
    add_nonneg (mul_nonneg h1t ha) (mul_nonneg ht0 hb)
  have hcvu : ∀ {a b c : ℝ}, a ≤ c → b ≤ c → (1 - t) * a + t * b ≤ c := fun ha hb => by nlinarith
  have hcvs : ∀ {a₁ a₂ b₁ b₂ : ℝ}, a₁ + a₂ ≤ 1 → b₁ + b₂ ≤ 1 →
      ((1 - t) * a₁ + t * b₁) + ((1 - t) * a₂ + t * b₂) ≤ 1 := fun ha hb => by nlinarith
  dsimp [convexCombo, feasibleSet, simplex2]
  exact ⟨⟨hcv0 f1l g1l, hcvu f1u g1u⟩,
    ⟨hcv0 f21 g21, hcv0 f22 g22, hcvs f2s g2s⟩,
    ⟨hcv0 f31 g31, hcv0 f32 g32, hcvs f3s g3s⟩,
    ⟨hcv0 f41 g41, hcv0 f42 g42, hcvs f4s g4s⟩,
    ⟨hcv0 f5l g5l, hcvu f5u g5u⟩⟩

lemma matched_mem_nashEquilibria {B : ℝ} {f : Profile} (hf : f ∈ feasibleSet B)
    (hm : IsMatched f) : f ∈ nashEquilibria B := by
  rcases hf with ⟨⟨f1l, f1u⟩, ⟨f21, f22, f2s⟩, ⟨f31, f32, f3s⟩, ⟨f41, f42, f4s⟩, ⟨f5l, f5u⟩⟩
  rcases hm with ⟨hm1, hm2, hm3, hm4⟩
  refine ⟨⟨⟨f1l, f1u⟩, ⟨f21, f22, f2s⟩, ⟨f31, f32, f3s⟩, ⟨f41, f42, f4s⟩, ⟨f5l, f5u⟩⟩, fun i => ?_⟩
  refine ⟨⟨⟨f1l, f1u⟩, ⟨f21, f22, f2s⟩, ⟨f31, f32, f3s⟩, ⟨f41, f42, f4s⟩, ⟨f5l, f5u⟩⟩,
    fun f' hf' hsame => ?_⟩
  rcases hf' with ⟨⟨f'1l, _⟩, ⟨f'21, f'22, _⟩, ⟨f'31, f'32, _⟩, ⟨f'41, f'42, _⟩, ⟨f'5l, _⟩⟩
  fin_cases i
  · simp only [SameOtherPlayers] at hsame
    simp only [playerUtil, realizedProfile, hsame, hm1, min_self]
    exact util_monoOn (le_min f'1l f21) (min_le_right _ _)
  · rcases hsame with ⟨hs1, hs22⟩
    simp only [playerUtil, realizedProfile, hs1, hs22, hm1, hm2, min_self]
    have h1 := util_monoOn (le_min f21 f'21) (min_le_left _ _)
    have h2 := util_monoOn (le_min f'22 f31) (min_le_right _ _)
    nlinarith
  · rcases hsame with ⟨hs1, hs21, hs222⟩
    simp only [playerUtil, realizedProfile, hs1, hs21, hs222, hm2, hm3, min_self]
    have h1 := util_monoOn (le_min f31 f'31) (min_le_left _ _)
    have h2 := util_monoOn (le_min f'32 f41) (min_le_right _ _)
    nlinarith
  · rcases hsame with ⟨hs1, hs21, hs221, hs5⟩
    simp only [playerUtil, realizedProfile, hs1, hs21, hs221, hs5, hm3, hm4, min_self]
    have h1 := util_monoOn (le_min f41 f'41) (min_le_left _ _)
    have h2 := util_monoOn (le_min f'42 f5l) (min_le_right _ _)
    nlinarith
  · rcases hsame with ⟨hs1, hs21, hs221, hs2221⟩
    simp only [playerUtil, realizedProfile, hs1, hs21, hs221, hs2221, hm4, min_self]
    exact util_monoOn (le_min f5l f'5l) (min_le_left _ _)

lemma zeroProfile_mem_feasible {B : ℝ} (hB : 0 ≤ B) : zeroProfile ∈ feasibleSet B := by
  dsimp [zeroProfile, feasibleSet, simplex2]
  exact ⟨⟨le_rfl, hB⟩, ⟨le_rfl, le_rfl, by norm_num⟩, ⟨le_rfl, le_rfl, by norm_num⟩,
    ⟨le_rfl, le_rfl, by norm_num⟩, ⟨le_rfl, hB⟩⟩

lemma zeroProfile_isMatched : IsMatched zeroProfile := ⟨rfl, rfl, rfl, rfl⟩

lemma matchedOf_mem_feasible {B : ℝ} {f : Profile} (hf : f ∈ feasibleSet B) :
    matchedOf f ∈ feasibleSet B := by
  rcases hf with ⟨⟨f1l, f1u⟩, ⟨f21, f22, f2s⟩, ⟨f31, f32, f3s⟩, ⟨f41, f42, f4s⟩, ⟨f5l, f5u⟩⟩
  refine ⟨⟨le_min f1l f21, (min_le_left _ _).trans f1u⟩,
    ⟨le_min f1l f21, le_min f22 f31, (add_le_add (min_le_right _ _) (min_le_left _ _)).trans f2s⟩,
    ⟨le_min f22 f31, le_min f32 f41, (add_le_add (min_le_right _ _) (min_le_left _ _)).trans f3s⟩,
    ⟨le_min f32 f41, le_min f42 f5l, (add_le_add (min_le_right _ _) (min_le_left _ _)).trans f4s⟩,
    ⟨le_min f42 f5l, (min_le_right _ _).trans f5u⟩⟩

lemma matchedOf_isMatched (f : Profile) : IsMatched (matchedOf f) := ⟨rfl, rfl, rfl, rfl⟩

lemma convexCombo_isMatched {t : ℝ} {f g : Profile} (hf : IsMatched f) (hg : IsMatched g) :
    IsMatched (convexCombo t f g) := by
  rcases hf with ⟨f1, f2, f3, f4⟩
  rcases hg with ⟨g1, g2, g3, g4⟩
  exact ⟨by dsimp [convexCombo]; rw [f1, g1], by dsimp [convexCombo]; rw [f2, g2],
    by dsimp [convexCombo]; rw [f3, g3], by dsimp [convexCombo]; rw [f4, g4]⟩

private lemma min_convexCombo_min {t a b : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    min ((1 - t) * min a b + t * a) ((1 - t) * min a b + t * b) = min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_left (by nlinarith)]; ring
  · rw [min_eq_right hba, min_eq_right (by nlinarith)]; ring

lemma convexCombo_matchedOf_ne {B t : ℝ} {f : Profile} (hf : f ∈ nashEquilibria B)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    convexCombo t (matchedOf f) f ∈ nashEquilibria B := by
  have hfeas_f : f ∈ feasibleSet B := hf.1
  have hfeas_m : matchedOf f ∈ feasibleSet B := matchedOf_mem_feasible hfeas_f
  have hfeas_g : convexCombo t (matchedOf f) f ∈ feasibleSet B :=
    convexCombo_mem_feasible hfeas_m hfeas_f ht0 ht1
  have hreal_g : realizedProfile (convexCombo t (matchedOf f) f) = realizedProfile f := by
    simp only [realizedProfile, convexCombo, matchedOf]
    exact Prod.ext (min_convexCombo_min ht0 ht1)
      (Prod.ext (min_convexCombo_min ht0 ht1)
        (Prod.ext (min_convexCombo_min ht0 ht1) (min_convexCombo_min ht0 ht1)))
  have hu_eq : ∀ i : Fin 5, playerUtil i (convexCombo t (matchedOf f) f) = playerUtil i f := by
    intro i; unfold playerUtil; rw [hreal_g]
  -- Each coordinate of `convexCombo t (matchedOf f) f` is `≤` the corresponding coordinate of `f`
  have hle1 : (convexCombo t (matchedOf f) f).1 ≤ f.1 := by
    dsimp [convexCombo, matchedOf, realizedProfile]; nlinarith [min_le_left f.1 f.2.1.1]
  have hle21 : (convexCombo t (matchedOf f) f).2.1.1 ≤ f.2.1.1 := by
    dsimp [convexCombo, matchedOf, realizedProfile]; nlinarith [min_le_right f.1 f.2.1.1]
  have hle22 : (convexCombo t (matchedOf f) f).2.1.2 ≤ f.2.1.2 := by
    dsimp [convexCombo, matchedOf, realizedProfile]; nlinarith [min_le_left f.2.1.2 f.2.2.1.1]
  have hle31 : (convexCombo t (matchedOf f) f).2.2.1.1 ≤ f.2.2.1.1 := by
    dsimp [convexCombo, matchedOf, realizedProfile]; nlinarith [min_le_right f.2.1.2 f.2.2.1.1]
  have hle32 : (convexCombo t (matchedOf f) f).2.2.1.2 ≤ f.2.2.1.2 := by
    dsimp [convexCombo, matchedOf, realizedProfile]; nlinarith [min_le_left f.2.2.1.2 f.2.2.2.1.1]
  have hle41 : (convexCombo t (matchedOf f) f).2.2.2.1.1 ≤ f.2.2.2.1.1 := by
    dsimp [convexCombo, matchedOf, realizedProfile]; nlinarith [min_le_right f.2.2.1.2 f.2.2.2.1.1]
  have hle42 : (convexCombo t (matchedOf f) f).2.2.2.1.2 ≤ f.2.2.2.1.2 := by
    dsimp [convexCombo, matchedOf, realizedProfile]; nlinarith [min_le_left f.2.2.2.1.2 f.2.2.2.2]
  have hle5 : (convexCombo t (matchedOf f) f).2.2.2.2 ≤ f.2.2.2.2 := by
    dsimp [convexCombo, matchedOf, realizedProfile]; nlinarith [min_le_right f.2.2.2.1.2 f.2.2.2.2]
  refine ⟨hfeas_g, fun i => ⟨hfeas_g, fun f' hf' hsame => ?_⟩⟩
  rw [hu_eq i]
  have hbr_f := (hf.2 i).2
  fin_cases i
  · -- Build matching deviation of player 1 at `f`
    let f'' : Profile := (f'.1, f.2)
    have hf''_feas : f'' ∈ feasibleSet B := ⟨hf'.1, hfeas_f.2⟩
    have hle_u : playerUtil 0 f' ≤ playerUtil 0 f'' := by
      simp only [SameOtherPlayers] at hsame
      simp only [playerUtil, realizedProfile, f'', hsame]
      exact util_monoOn (le_min hf'.1.1 hfeas_g.2.1.1) (min_le_min_left f'.1 hle21)
    exact hle_u.trans (hbr_f f'' hf''_feas rfl)
  · let f'' : Profile := (f.1, f'.2.1, f.2.2)
    have hf''_feas : f'' ∈ feasibleSet B := ⟨hfeas_f.1, hf'.2.1, hfeas_f.2.2⟩
    have hle_u : playerUtil 1 f' ≤ playerUtil 1 f'' := by
      rcases hsame with ⟨hs1, hs22⟩
      simp only [playerUtil, realizedProfile, f'', hs1, hs22]
      have hu1 := util_monoOn (le_min hfeas_g.1.1 hf'.2.1.1) (min_le_min_right f'.2.1.1 hle1)
      have hu2 := util_monoOn (le_min hf'.2.1.2.1 hfeas_g.2.2.1.1) (min_le_min_left f'.2.1.2 hle31)
      nlinarith
    exact hle_u.trans (hbr_f f'' hf''_feas ⟨rfl, rfl⟩)
  · let f'' : Profile := (f.1, f.2.1, f'.2.2.1, f.2.2.2)
    have hf''_feas : f'' ∈ feasibleSet B := ⟨hfeas_f.1, hfeas_f.2.1, hf'.2.2.1, hfeas_f.2.2.2⟩
    have hle_u : playerUtil 2 f' ≤ playerUtil 2 f'' := by
      rcases hsame with ⟨hs1, hs21, hs222⟩
      simp only [playerUtil, realizedProfile, f'', hs1, hs21, hs222]
      have hu1 := util_monoOn (le_min hfeas_g.2.1.2.1 hf'.2.2.1.1) (min_le_min_right f'.2.2.1.1 hle22)
      have hu2 := util_monoOn (le_min hf'.2.2.1.2.1 hfeas_g.2.2.2.1.1) (min_le_min_left f'.2.2.1.2 hle41)
      nlinarith
    exact hle_u.trans (hbr_f f'' hf''_feas ⟨rfl, rfl, rfl⟩)
  · let f'' : Profile := (f.1, f.2.1, f.2.2.1, f'.2.2.2.1, f.2.2.2.2)
    have hf''_feas : f'' ∈ feasibleSet B :=
      ⟨hfeas_f.1, hfeas_f.2.1, hfeas_f.2.2.1, hf'.2.2.2.1, hfeas_f.2.2.2.2⟩
    have hle_u : playerUtil 3 f' ≤ playerUtil 3 f'' := by
      rcases hsame with ⟨hs1, hs21, hs221, hs5⟩
      simp only [playerUtil, realizedProfile, f'', hs1, hs21, hs221, hs5]
      have hu1 := util_monoOn (le_min hfeas_g.2.2.1.2.1 hf'.2.2.2.1.1) (min_le_min_right f'.2.2.2.1.1 hle32)
      have hu2 := util_monoOn (le_min hf'.2.2.2.1.2.1 hfeas_g.2.2.2.2.1) (min_le_min_left f'.2.2.2.1.2 hle5)
      nlinarith
    exact hle_u.trans (hbr_f f'' hf''_feas ⟨rfl, rfl, rfl, rfl⟩)
  · let f'' : Profile := (f.1, f.2.1, f.2.2.1, f.2.2.2.1, f'.2.2.2.2)
    have hf''_feas : f'' ∈ feasibleSet B :=
      ⟨hfeas_f.1, hfeas_f.2.1, hfeas_f.2.2.1, hfeas_f.2.2.2.1, hf'.2.2.2.2⟩
    have hle_u : playerUtil 4 f' ≤ playerUtil 4 f'' := by
      rcases hsame with ⟨hs1, hs21, hs221, hs2221⟩
      simp only [playerUtil, realizedProfile, f'', hs1, hs21, hs221, hs2221]
      exact util_monoOn (le_min hfeas_g.2.2.2.1.2.1 hf'.2.2.2.2.1) (min_le_min_right f'.2.2.2.2 hle42)
    exact hle_u.trans (hbr_f f'' hf''_feas ⟨rfl, rfl, rfl, rfl⟩)

/-- Claim C1: the Nash-equilibrium set `NE` of `G_B` is path-connected. -/
theorem nashEquilibria_isPathConnected (B : ℝ) (hB : 1 ≤ B) :
    IsPathConnected (nashEquilibria B) := by
  have hz_feas : zeroProfile ∈ feasibleSet B := zeroProfile_mem_feasible (by linarith)
  have hz_ne : zeroProfile ∈ nashEquilibria B :=
    matched_mem_nashEquilibria hz_feas zeroProfile_isMatched
  refine ⟨zeroProfile, hz_ne, fun f hf => ?_⟩
  have hm_feas : matchedOf f ∈ feasibleSet B := matchedOf_mem_feasible hf.1
  have h1 : JoinedIn (nashEquilibria B) zeroProfile (matchedOf f) := by
    refine JoinedIn.ofLine (f := fun t : ℝ => convexCombo t zeroProfile (matchedOf f))
      (continuous_convexCombo _ _).continuousOn (convexCombo_zero _ _) (convexCombo_one _ _) ?_
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact matched_mem_nashEquilibria (convexCombo_mem_feasible hz_feas hm_feas ht0 ht1)
      (convexCombo_isMatched zeroProfile_isMatched (matchedOf_isMatched f))
  have h2 : JoinedIn (nashEquilibria B) (matchedOf f) f := by
    refine JoinedIn.ofLine (f := fun t : ℝ => convexCombo t (matchedOf f) f)
      (continuous_convexCombo _ _).continuousOn (convexCombo_zero _ _) (convexCombo_one _ _) ?_
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact convexCombo_matchedOf_ne hf ht0 ht1
  exact h1.trans h2

/-! ### Claim C2: Equilibria `A` and `B*` and Their Social Welfares -/

lemma socialWelfare_eq_of_realizedProfile_eq {f g : Profile}
    (h : realizedProfile f = realizedProfile g) :
    socialWelfare f = socialWelfare g := by
  unfold socialWelfare playerUtil
  rw [h]

lemma socialWelfare_of_profileA {f : Profile} (hf : realizedProfile f = profileA) :
    socialWelfare f = 1831 / 400 := by
  unfold socialWelfare
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, playerUtil, hf, profileA, util]
  norm_num

lemma socialWelfare_of_profileB {f : Profile} (hf : realizedProfile f = profileB) :
    socialWelfare f = 9 / 2 := by
  unfold socialWelfare
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, playerUtil, hf, profileB, util]
  norm_num

/-- Claim C2: there exist Nash equilibria of `G_B` realizing `A = (4/5, 1/5, 1/2, 1/2)` and
`B* = (4/5, 1/5, 3/5, 2/5)` with `SW(A) = 1831/400`, `SW(B*) = 9/2`, and difference `31/400`. -/
theorem two_equilibria_distinct_welfare (B : ℝ) (hB : 1 ≤ B) :
    (∃ fA ∈ nashEquilibria B, realizedProfile fA = profileA ∧ socialWelfare fA = 1831 / 400) ∧
    (∃ fB ∈ nashEquilibria B, realizedProfile fB = profileB ∧ socialWelfare fB = 9 / 2) ∧
    (1831 / 400 : ℝ) - (9 / 2 : ℝ) = 31 / 400 ∧
    (1831 / 400 : ℝ) ≠ (9 / 2 : ℝ) := by
  have hA_feas : profileAFull ∈ feasibleSet B := by
    dsimp [profileAFull, feasibleSet, simplex2]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by linarith⟩⟩
  have hA_ne : profileAFull ∈ nashEquilibria B :=
    matched_mem_nashEquilibria hA_feas ⟨rfl, rfl, rfl, rfl⟩
  have hA_real : realizedProfile profileAFull = profileA := by
    simp [profileAFull, realizedProfile, profileA]
  have hB_feas : profileBFull ∈ feasibleSet B := by
    dsimp [profileBFull, feasibleSet, simplex2]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by linarith⟩⟩
  have hB_ne : profileBFull ∈ nashEquilibria B :=
    matched_mem_nashEquilibria hB_feas ⟨rfl, rfl, rfl, rfl⟩
  have hB_real : realizedProfile profileBFull = profileB := by
    simp [profileBFull, realizedProfile, profileB]
  exact ⟨⟨profileAFull, hA_ne, hA_real, socialWelfare_of_profileA hA_real⟩,
    ⟨profileBFull, hB_ne, hB_real, socialWelfare_of_profileB hB_real⟩,
    by norm_num, by norm_num⟩

end ResourceAllocGame

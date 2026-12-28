/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import BallantineBeckMerca.Definitions
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
# Proof of Conjecture 1 (ii) of Ballantine–Beck–Merca (arXiv:2408.13346)

We prove that `distinctCount 3 n ≤ oddCount 3 n` for all `n ≥ 21`, settling
`Arxiv2408_13346.oddCount_three_ge_distinctCount_three`.
-/

open Finset Multiset
open Arxiv2408_13346

namespace Arxiv2408Proof

/-- `q n` is the number of strict (distinct-part) partitions of `n`, equal to the number of odd
partitions of `n` by Euler's partition theorem (`Nat.Partition.card_odds_eq_card_distincts`). -/
def q (n : ℕ) : ℕ := (Nat.Partition.distincts n).card

lemma q_eq_card_odds (n : ℕ) : q n = (Nat.Partition.odds n).card :=
  (Nat.Partition.card_odds_eq_card_distincts n).symm

lemma q_zero : q 0 = 1 := by
  simp [q, Nat.Partition.distincts]

lemma mem_odds_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.odds n ↔ ∀ i ∈ p.parts, Odd i := by
  simp [Nat.Partition.odds, Nat.Partition.restricted, Nat.not_even_iff_odd]

lemma mem_distincts_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.distincts n ↔ p.parts.Nodup := by
  simp [Nat.Partition.distincts]

lemma multiset_exists_cons {α : Type*} {s : Multiset α} (h : 0 < s.card) :
    ∃ a t, s = a ::ₘ t := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a t _ => exact ⟨a, t, rfl⟩

lemma multiset_singleton_inj {α : Type*} {a b : α} (h : ({a} : Multiset α) = {b}) : a = b := by
  have : a ∈ ({b} : Multiset α) := h ▸ Multiset.mem_singleton_self a
  exact Multiset.mem_singleton.mp this

/- ============================================================================
   Section 1: Lower bound `q (n - 2) ≤ oddCount 3 n` and disjointness lemmas
   ============================================================================ -/

lemma count_map_mul_left {s : Multiset ℕ} {a x : ℕ} (ha : 0 < a) :
    (s.map (a * ·)).count x = if a ∣ x then s.count (x / a) else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.map_cons, Multiset.count_cons, ih]
    by_cases hdvd : a ∣ x
    · have hiff : x = a * b ↔ x / a = b := by
        constructor
        · intro h; subst h; exact Nat.mul_div_cancel_left b ha
        · intro h; subst h; exact (Nat.mul_div_cancel' hdvd).symm
      simp [hdvd, Multiset.count_cons, hiff]
    · have hne : x ≠ a * b := fun h => hdvd ⟨b, h⟩
      simp [hdvd, hne]

lemma powersetCard_one_map_prod (s : Multiset ℕ) :
    (s.powersetCard 1).map Multiset.prod = s := by
  rw [Multiset.powersetCard_one, Multiset.map_map]
  simp

lemma powersetCard_map_prod_count_one (k : ℕ) (s : Multiset ℕ) (hpos : ∀ y ∈ s, 0 < y) :
    ((s.powersetCard k).map Multiset.prod).count 1 = (s.count 1).choose k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k <;> simp
  | cons a t ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a t)
    have ht : ∀ y ∈ t, 0 < y := fun y hy => hpos y (Multiset.mem_cons_of_mem hy)
    cases k with
    | zero => simp
    | succ k =>
      rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.count_add, ih (k + 1) ht]
      rw [Multiset.map_map]
      have hmap : Multiset.prod ∘ (a ::ₘ ·) = (a * ·) ∘ Multiset.prod := by ext u; simp
      rw [hmap, ← Multiset.map_map, count_map_mul_left ha]
      by_cases ha1 : a = 1
      · subst ha1
        simp only [one_dvd, ↓reduceIte, Nat.div_one, ih k ht, Multiset.count_cons_self]
        rw [Nat.choose_succ_succ, add_comm]
      · have hndvd : ¬ a ∣ 1 := fun h => ha1 (Nat.dvd_one.mp h)
        simp only [hndvd, ↓reduceIte, add_zero, Multiset.count_cons_of_ne (Ne.symm ha1)]

lemma count_powersetCard_filter_lt (k : ℕ) (s : Multiset ℕ) (hpos : ∀ y ∈ s, 0 < y)
    {y x : ℕ} (hyx : y < x) :
    ((s.powersetCard k).map Multiset.prod).count y =
      (((s.filter (· < x)).powersetCard k).map Multiset.prod).count y := by
  induction s using Multiset.induction_on generalizing k y with
  | empty => simp
  | cons a t ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a t)
    have ht : ∀ z ∈ t, 0 < z := fun z hz => hpos z (Multiset.mem_cons_of_mem hz)
    cases k with
    | zero => simp
    | succ k =>
      rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.count_add, ih (k + 1) ht hyx]
      rw [Multiset.map_map]
      have hmap : Multiset.prod ∘ (a ::ₘ ·) = (a * ·) ∘ Multiset.prod := by ext u; simp
      rw [hmap, ← Multiset.map_map, count_map_mul_left ha]
      by_cases hax : a < x
      · rw [Multiset.filter_cons_of_pos (p := (· < x)) t hax, Multiset.powersetCard_cons,
            Multiset.map_add, Multiset.count_add, Multiset.map_map, hmap,
            ← Multiset.map_map, count_map_mul_left ha]
        congr 1
        split_ifs with hdvd
        · exact ih k ht (lt_of_le_of_lt (Nat.div_le_self y a) hyx)
        · rfl
      · rw [Multiset.filter_cons_of_neg (p := (· < x)) t hax]
        have hzero : (if a ∣ y then ((t.powersetCard k).map Multiset.prod).count (y / a) else 0) = 0 := by
          split_ifs with hdvd
          · rcases Nat.eq_zero_or_pos y with rfl | hypos
            · rw [Nat.zero_div]
              apply Multiset.count_eq_zero_of_notMem
              simp only [Multiset.mem_map, Multiset.mem_powersetCard, not_exists, not_and]
              intro u ⟨hu, _⟩
              exact ne_of_gt (Multiset.prod_pos fun z hz => ht z (Multiset.mem_of_le hu hz))
            · exfalso
              have hle : a ≤ y := Nat.le_of_dvd hypos hdvd
              omega
          · rfl
        rw [hzero, add_zero]

lemma powersetCard_two_map_prod_count_gt_one (s : Multiset ℕ) (hpos : ∀ y ∈ s, 0 < y)
    {x : ℕ} (hx : 2 ≤ x) :
    ((s.powersetCard 2).map Multiset.prod).count x =
      s.count 1 * s.count x + (((s.filter (· < x)).powersetCard 2).map Multiset.prod).count x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a t)
    have ht : ∀ z ∈ t, 0 < z := fun z hz => hpos z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.count_add, ih ht]
    rw [Multiset.map_map]
    have hmap : Multiset.prod ∘ (a ::ₘ ·) = (a * ·) ∘ Multiset.prod := by ext u; simp
    rw [hmap, ← Multiset.map_map, count_map_mul_left ha, powersetCard_one_map_prod]
    by_cases ha1 : a = 1
    · subst ha1
      have h1x : 1 < x := by omega
      simp only [one_dvd, ↓reduceIte, Nat.div_one]
      rw [Multiset.filter_cons_of_pos (p := (· < x)) t h1x,
          Multiset.powersetCard_cons, Multiset.map_add, Multiset.count_add,
          Multiset.map_map, hmap, ← Multiset.map_map, count_map_mul_left (by omega : 0 < 1)]
      simp only [one_dvd, ↓reduceIte, Nat.div_one, powersetCard_one_map_prod]
      rw [Multiset.count_filter_of_neg (p := (· < x)) (lt_irrefl x),
          Multiset.count_cons_self, Multiset.count_cons_of_ne (by omega : x ≠ 1)]
      ring
    · by_cases hax : a = x
      · subst hax
        simp only [dvd_refl, ↓reduceIte, Nat.div_self ha]
        rw [Multiset.filter_cons_of_neg (p := (· < a)) t (lt_irrefl a),
            Multiset.count_cons_of_ne (Ne.symm ha1), Multiset.count_cons_self]
        ring
      · by_cases halt : a < x
        · rw [Multiset.filter_cons_of_pos (p := (· < x)) t halt, Multiset.powersetCard_cons,
              Multiset.map_add, Multiset.count_add, Multiset.map_map, hmap,
              ← Multiset.map_map, count_map_mul_left ha, powersetCard_one_map_prod,
              Multiset.count_cons_of_ne (Ne.symm ha1), Multiset.count_cons_of_ne (Ne.symm hax)]
          have hdiv : ∀ (_ : a ∣ x), x / a < x := fun _ => Nat.div_lt_self (by omega) (by omega)
          have hfc : (if a ∣ x then t.count (x / a) else 0) =
              (if a ∣ x then (t.filter (· < x)).count (x / a) else 0) := by
            split_ifs with hdvd
            · exact (Multiset.count_filter_of_pos (p := (· < x)) (hdiv hdvd)).symm
            · rfl
          rw [hfc]; ring
        · have hndvd : ¬ a ∣ x := fun hdvd => by
            have := Nat.le_of_dvd (by omega) hdvd; omega
          simp only [hndvd, ↓reduceIte, add_zero]
          rw [Multiset.filter_cons_of_neg (p := (· < x)) t halt,
              Multiset.count_cons_of_ne (Ne.symm ha1), Multiset.count_cons_of_ne (Ne.symm hax)]

lemma powersetCard_three_map_prod_count_gt_one (s : Multiset ℕ) (hpos : ∀ y ∈ s, 0 < y)
    {x : ℕ} (hx : 2 ≤ x) :
    ((s.powersetCard 3).map Multiset.prod).count x =
      (s.count 1).choose 2 * s.count x +
        (((s.filter (· < x)).powersetCard 3).map Multiset.prod).count x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a t)
    have ht : ∀ z ∈ t, 0 < z := fun z hz => hpos z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.count_add, ih ht]
    rw [Multiset.map_map]
    have hmap : Multiset.prod ∘ (a ::ₘ ·) = (a * ·) ∘ Multiset.prod := by ext u; simp
    rw [hmap, ← Multiset.map_map, count_map_mul_left ha]
    by_cases ha1 : a = 1
    · subst ha1
      have h1x : 1 < x := by omega
      simp only [one_dvd, ↓reduceIte, Nat.div_one]
      rw [powersetCard_two_map_prod_count_gt_one t ht hx,
          Multiset.filter_cons_of_pos (p := (· < x)) t h1x, Multiset.powersetCard_cons,
          Multiset.map_add, Multiset.count_add, Multiset.map_map, hmap,
          ← Multiset.map_map, count_map_mul_left (by omega : 0 < 1)]
      simp only [one_dvd, ↓reduceIte, Nat.div_one]
      rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (by omega : x ≠ 1),
          Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    · by_cases hax : a = x
      · subst hax
        simp only [dvd_refl, ↓reduceIte, Nat.div_self ha]
        rw [powersetCard_map_prod_count_one 2 t ht,
            Multiset.filter_cons_of_neg (p := (· < a)) t (lt_irrefl a),
            Multiset.count_cons_of_ne (Ne.symm ha1), Multiset.count_cons_self]
        ring
      · by_cases halt : a < x
        · rw [Multiset.filter_cons_of_pos (p := (· < x)) t halt, Multiset.powersetCard_cons,
              Multiset.map_add, Multiset.count_add, Multiset.map_map, hmap,
              ← Multiset.map_map, count_map_mul_left ha,
              Multiset.count_cons_of_ne (Ne.symm ha1), Multiset.count_cons_of_ne (Ne.symm hax)]
          have hfc : (if a ∣ x then ((t.powersetCard 2).map Multiset.prod).count (x / a) else 0) =
              (if a ∣ x then (((t.filter (· < x)).powersetCard 2).map Multiset.prod).count (x / a) else 0) := by
            split_ifs with hdvd
            · exact count_powersetCard_filter_lt 2 t ht (Nat.div_lt_self (by omega) (by omega))
            · rfl
          rw [hfc]; ring
        · have hndvd : ¬ a ∣ x := fun hdvd => by
            have := Nat.le_of_dvd (by omega) hdvd; omega
          simp only [hndvd, ↓reduceIte, add_zero]
          rw [Multiset.filter_cons_of_neg (p := (· < x)) t halt,
              Multiset.count_cons_of_ne (Ne.symm ha1), Multiset.count_cons_of_ne (Ne.symm hax)]

lemma choose_three_strictMono {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    a.choose 3 < b.choose 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  induction k with
  | zero =>
    rw [add_zero]
    have hch : (a + 1).choose 3 = a.choose 2 + a.choose 3 := Nat.choose_succ_succ a 2
    have hpos : 0 < a.choose 2 := Nat.choose_pos ha
    omega
  | succ k ih =>
    rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega]
    have hch : (a + k + 1 + 1).choose 3 = (a + k + 1).choose 2 + (a + k + 1).choose 3 :=
      Nat.choose_succ_succ (a + k + 1) 2
    have hpos : 0 < (a + k + 1).choose 2 := Nat.choose_pos (by omega)
    omega

lemma choose_three_inj {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a.choose 3 = b.choose 3) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd h (ne_of_lt (choose_three_strictMono ha hlt))
  · exact absurd h (ne_of_gt (choose_three_strictMono hb hgt))

/-- `pre 3` is injective on partitions of `n` containing at least two `1`s. -/
theorem pre3_injOn_count_one_ge_two (n : ℕ) :
    Set.InjOn (pre 3) {p : Nat.Partition n | 2 ≤ p.parts.count 1} := by
  intro p₁ hp₁ p₂ hp₂ hpre
  have hpos₁ : ∀ y ∈ p₁.parts, 0 < y := fun y hy => p₁.parts_pos hy
  have hpos₂ : ∀ y ∈ p₂.parts, 0 < y := fun y hy => p₂.parts_pos hy
  have hc1 : p₁.parts.count 1 = p₂.parts.count 1 := by
    apply choose_three_inj hp₁ hp₂
    rw [← powersetCard_map_prod_count_one 3 p₁.parts hpos₁,
        ← powersetCard_map_prod_count_one 3 p₂.parts hpos₂]
    exact congrArg (fun m => m.count 1) hpre
  suffices hparts : p₁.parts = p₂.parts by
    cases p₁; cases p₂; simp only [Nat.Partition.mk.injEq]; exact hparts
  ext x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases x with _ | _ | x'
    · rw [Multiset.count_eq_zero_of_notMem (fun h => Nat.lt_irrefl 0 (hpos₁ 0 h)),
          Multiset.count_eq_zero_of_notMem (fun h => Nat.lt_irrefl 0 (hpos₂ 0 h))]
    · exact hc1
    · set x := x' + 2
      have hx : 2 ≤ x := by omega
      have hfilt : p₁.parts.filter (· < x) = p₂.parts.filter (· < x) := by
        ext y
        by_cases hyx : y < x
        · rw [Multiset.count_filter_of_pos (p := (· < x)) hyx,
              Multiset.count_filter_of_pos (p := (· < x)) hyx]
          exact ih y hyx
        · rw [Multiset.count_filter_of_neg (p := (· < x)) hyx,
              Multiset.count_filter_of_neg (p := (· < x)) hyx]
      have hcnt : (pre 3 p₁).count x = (pre 3 p₂).count x := congrArg (fun m => m.count x) hpre
      unfold pre at hcnt
      rw [powersetCard_three_map_prod_count_gt_one p₁.parts hpos₁ hx,
          powersetCard_three_map_prod_count_gt_one p₂.parts hpos₂ hx,
          hc1, hfilt] at hcnt
      have hmul : (p₂.parts.count 1).choose 2 * p₁.parts.count x =
                  (p₂.parts.count 1).choose 2 * p₂.parts.count x :=
        Nat.add_right_cancel hcnt
      have hchpos : 0 < (p₂.parts.count 1).choose 2 := Nat.choose_pos hp₂
      exact Nat.eq_of_mul_eq_mul_left hchpos hmul

lemma pre_odd_of_mem_odds {n : ℕ} {p : Nat.Partition n} (hp : p ∈ Nat.Partition.odds n) :
    ∀ x ∈ pre 3 p, Odd x := by
  intro x hx
  simp only [pre, Multiset.mem_map, Multiset.mem_powersetCard] at hx
  rcases hx with ⟨s, ⟨hs, _⟩, rfl⟩
  rw [mem_odds_iff] at hp
  have hodd : ∀ y ∈ s, Odd y := fun y hy => hp y (Multiset.mem_of_le hs hy)
  suffices ∀ u : Multiset ℕ, (∀ y ∈ u, Odd y) → Odd u.prod from this s hodd
  intro u
  induction u using Multiset.induction_on with
  | empty => intro _; simp
  | cons a t ih =>
    intro hu
    rw [Multiset.prod_cons]
    exact (hu a (Multiset.mem_cons_self a t)).mul
      (ih fun y hy => hu y (Multiset.mem_cons_of_mem hy))

/-- Adding two `1`s gives an injection from `odds (n - 2)` into `{p ∈ odds n | 2 ≤ count 1}`. -/
def addTwoOnes {n : ℕ} (hn : 2 ≤ n) (p : Nat.Partition (n - 2)) : Nat.Partition n where
  parts := 1 ::ₘ 1 ::ₘ p.parts
  parts_pos := by
    intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · exact p.parts_pos hx
  parts_sum := by
    simp only [Multiset.sum_cons, p.parts_sum]
    omega

lemma addTwoOnes_mem_odds {n : ℕ} (hn : 2 ≤ n) {p : Nat.Partition (n - 2)}
    (hp : p ∈ Nat.Partition.odds (n - 2)) :
    addTwoOnes hn p ∈ (Nat.Partition.odds n).filter (fun r => 2 ≤ r.parts.count 1) := by
  rw [Finset.mem_filter, mem_odds_iff]
  rw [mem_odds_iff] at hp
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [addTwoOnes, Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact odd_one
    · exact odd_one
    · exact hp x hx
  · simp [addTwoOnes]

lemma addTwoOnes_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (addTwoOnes hn) := by
  intro p₁ p₂ h
  have hparts : (1 ::ₘ 1 ::ₘ p₁.parts) = (1 ::ₘ 1 ::ₘ p₂.parts) := congrArg Nat.Partition.parts h
  have hp : p₁.parts = p₂.parts := by
    simpa [Multiset.cons_inj_right] using hparts
  cases p₁; cases p₂; simp only [Nat.Partition.mk.injEq]; exact hp

lemma card_odds_ge_two_ones {n : ℕ} (hn : 2 ≤ n) :
    q (n - 2) ≤ ((Nat.Partition.odds n).filter (fun r => 2 ≤ r.parts.count 1)).card := by
  rw [q_eq_card_odds]
  exact Finset.card_le_card_of_injOn (addTwoOnes hn)
    (fun p hp => addTwoOnes_mem_odds hn hp)
    (fun _ _ _ _ h => addTwoOnes_injective hn h)

lemma oddCount_eq_card_image (n : ℕ) :
    oddCount 3 n =
      ((Finset.univ : Finset (Nat.Partition n)).image (pre 3) |>.filter (fun m => ∀ x ∈ m, Odd x)).card := by
  unfold oddCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp

/-- Core lower bound: `q (n - 2) ≤ oddCount 3 n` for all `n ≥ 2`. -/
theorem q_sub_two_le_oddCount {n : ℕ} (hn : 2 ≤ n) : q (n - 2) ≤ oddCount 3 n := by
  rw [oddCount_eq_card_image]
  set S := (Nat.Partition.odds n).filter (fun r => 2 ≤ r.parts.count 1)
  calc q (n - 2)
      ≤ S.card := card_odds_ge_two_ones hn
    _ = (S.image (pre 3)).card := by
        rw [Finset.card_image_of_injOn]
        intro p₁ hp₁ p₂ hp₂ h
        exact pre3_injOn_count_one_ge_two n (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 h
    _ ≤ (((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter (fun m => ∀ x ∈ m, Odd x)).card := by
        apply Finset.card_le_card
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p),
               pre_odd_of_mem_odds (Finset.mem_filter.mp hp).1⟩

/- Disjointness lemmas for extra odd partitions (used for small `n ≤ 59`) -/

lemma not_nodup_pre3_of_count_one_ge_two {n : ℕ} {p : Nat.Partition n}
    (h1 : 2 ≤ p.parts.count 1) (hc : 4 ≤ p.parts.card) : ¬ (pre 3 p).Nodup := by
  have hle : Multiset.replicate 2 1 ≤ p.parts := Multiset.le_count_iff_replicate_le.mp h1
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have htc : 2 ≤ t.card := by
    have := congrArg Multiset.card ht; simp at this; omega
  obtain ⟨a, t₁, rfl⟩ := multiset_exists_cons (by omega : 0 < t.card)
  obtain ⟨b, t₂, rfl⟩ := multiset_exists_cons (by simp at htc; omega : 0 < t₁.card)
  intro hnd
  have hsub : Multiset.replicate 2 (a * b) ≤ pre 3 p := by
    have h4 : (1 ::ₘ 1 ::ₘ a ::ₘ b ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
      rw [ht]
      simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
                 Multiset.zero_add, Multiset.cons_le_cons_iff]
      exact Multiset.zero_le t₂
    have hpm : (Multiset.powersetCard 3 (1 ::ₘ 1 ::ₘ a ::ₘ b ::ₘ 0)).map Multiset.prod ≤ pre 3 p :=
      Multiset.map_le_map (Multiset.powersetCard_mono 3 h4)
    have hcomp : Multiset.replicate 2 (a * b) ≤
        (Multiset.powersetCard 3 (1 ::ₘ 1 ::ₘ a ::ₘ b ::ₘ 0)).map Multiset.prod := by
      rw [Multiset.le_iff_count]
      intro y
      simp only [Multiset.powersetCard_cons, Multiset.powersetCard_zero_right,
                 Multiset.powersetCard_zero_left, Multiset.map_add, Multiset.map_map,
                 Multiset.map_singleton, Multiset.zero_add,
                 Multiset.prod_cons, Multiset.prod_zero, mul_one, one_mul,
                 Function.comp_def, Multiset.count_add, Multiset.count_singleton]
      by_cases hy : y = a * b
      · subst hy; simp; omega
      · rw [Multiset.count_replicate]; simp only [Ne.symm hy, ↓reduceIte]; omega
    exact hcomp.trans hpm
  have hc2 : 2 ≤ (pre 3 p).count (a * b) := Multiset.le_count_iff_replicate_le.mpr hsub
  have hc1 : (pre 3 p).count (a * b) ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd (a * b)
  omega

lemma exists_le_half_pre3_of_count_one_ge_two {n : ℕ} {p : Nat.Partition n}
    (h1 : 2 ≤ p.parts.count 1) (hc : 4 ≤ p.parts.card) :
    ∃ x ∈ pre 3 p, x ≤ (n - 2) / 2 := by
  have hle : Multiset.replicate 2 1 ≤ p.parts := Multiset.le_count_iff_replicate_le.mp h1
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have htc : 2 ≤ t.card := by
    have := congrArg Multiset.card ht; simp at this; omega
  have htsum : t.sum = n - 2 := by
    have := congrArg Multiset.sum ht; simp [p.parts_sum] at this; omega
  obtain ⟨a, t₁, rfl⟩ := multiset_exists_cons (by omega : 0 < t.card)
  obtain ⟨b, t₂, rfl⟩ := multiset_exists_cons (by simp at htc; omega : 0 < t₁.card)
  have hab : a + b ≤ n - 2 := by
    have : a + b + t₂.sum = n - 2 := by simpa [Multiset.sum_cons, add_assoc] using htsum
    omega
  have hmem : ∀ z ∈ (a ::ₘ b ::ₘ t₂), z ∈ pre 3 p := by
    intro z hz
    simp only [pre, Multiset.mem_map, Multiset.mem_powersetCard]
    refine ⟨1 ::ₘ 1 ::ₘ z ::ₘ 0, ⟨?_, by simp⟩, by simp⟩
    rw [ht]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
               Multiset.zero_add, Multiset.cons_le_cons_iff]
    exact Multiset.singleton_le.mpr hz
  by_cases h : a ≤ b
  · exact ⟨a, hmem a (Multiset.mem_cons_self _ _), by omega⟩
  · exact ⟨b, hmem b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)), by omega⟩

lemma pre3_eq_singleton_sub_two_of_card_three {n : ℕ} {p : Nat.Partition n}
    (h1 : 2 ≤ p.parts.count 1) (hc : p.parts.card = 3) :
    pre 3 p = {n - 2} := by
  have hle : Multiset.replicate 2 1 ≤ p.parts := Multiset.le_count_iff_replicate_le.mp h1
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have htc : t.card = 1 := by
    have := congrArg Multiset.card ht; simp [hc] at this; omega
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp htc
  have ha : a = n - 2 := by
    have := congrArg Multiset.sum ht; simp [p.parts_sum] at this; omega
  subst ha
  have hp : p.parts = 1 ::ₘ 1 ::ₘ (n - 2) ::ₘ 0 := by
    simpa [Multiset.replicate_succ, Multiset.replicate_zero] using ht
  unfold pre
  rw [hp, show (1 ::ₘ 1 ::ₘ (n - 2) ::ₘ 0 : Multiset ℕ).powersetCard 3 =
      {1 ::ₘ 1 ::ₘ (n - 2) ::ₘ 0} from by
    have hcard : (1 ::ₘ 1 ::ₘ (n - 2) ::ₘ 0 : Multiset ℕ).card = 3 := by simp
    simpa [hcard] using Multiset.powersetCard_self (1 ::ₘ 1 ::ₘ (n - 2) ::ₘ 0 : Multiset ℕ)]
  simp

lemma pre3_not_in_ge_two_ones {n : ℕ} {p : Nat.Partition n}
    (hcrit : (p.parts.card = 3 ∧ p.parts.prod ≠ n - 2) ∨
             (4 ≤ p.parts.card ∧ ((pre 3 p).Nodup ∨ ∀ x ∈ pre 3 p, (n - 2) / 2 < x))) :
    ∀ r : Nat.Partition n, 2 ≤ r.parts.count 1 → pre 3 p ≠ pre 3 r := by
  intro r hr heq
  have hcard : (pre 3 p).card = (pre 3 r).card := congrArg Multiset.card heq
  simp only [pre, Multiset.card_map, Multiset.card_powersetCard] at hcard
  rcases hcrit with ⟨hpc3, hprod⟩ | ⟨hpc4, hnd | hgt⟩
  · rw [hpc3] at hcard
    have hrc3 : r.parts.card = 3 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · rw [Nat.choose_eq_zero_of_lt hlt] at hcard; norm_num at hcard
      · have hge : 4 ≤ r.parts.card := by omega
        have : 4 ≤ (r.parts.card).choose 3 :=
          calc 4 = (4 : ℕ).choose 3 := by decide
            _ ≤ (r.parts.card).choose 3 := Nat.choose_le_choose 3 hge
        norm_num at hcard; omega
    have hrpre := pre3_eq_singleton_sub_two_of_card_three hr hrc3
    have hppre : pre 3 p = {p.parts.prod} := by
      unfold pre
      rw [← hpc3, Multiset.powersetCard_self, Multiset.map_singleton]
    rw [hppre, hrpre] at heq
    exact hprod (multiset_singleton_inj heq)
  · have hrc4 : 4 ≤ r.parts.card := by
      by_contra hlt; push Not at hlt
      have hle1 : (r.parts.card).choose 3 ≤ 1 := by
        interval_cases r.parts.card <;> decide
      have hge4 : 4 ≤ (p.parts.card).choose 3 :=
        calc 4 = (4 : ℕ).choose 3 := by decide
          _ ≤ (p.parts.card).choose 3 := Nat.choose_le_choose 3 hpc4
      omega
    exact not_nodup_pre3_of_count_one_ge_two hr hrc4 (heq ▸ hnd)
  · have hrc4 : 4 ≤ r.parts.card := by
      by_contra hlt; push Not at hlt
      have hle1 : (r.parts.card).choose 3 ≤ 1 := by
        interval_cases r.parts.card <;> decide
      have hge4 : 4 ≤ (p.parts.card).choose 3 :=
        calc 4 = (4 : ℕ).choose 3 := by decide
          _ ≤ (p.parts.card).choose 3 := Nat.choose_le_choose 3 hpc4
      omega
    obtain ⟨x, hxmem, hxle⟩ := exists_le_half_pre3_of_count_one_ge_two hr hrc4
    have := hgt x (heq.symm ▸ hxmem)
    omega

/- ============================================================================
   Section 2: Upper bound on `distinctCount 3 n` and `qAvoid A`
   ============================================================================ -/

lemma nodup_parts_of_nodup_pre3 {n : ℕ} {p : Nat.Partition n}
    (hc : 4 ≤ p.parts.card) (hnd : (pre 3 p).Nodup) : p.parts.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra hgt
  push Not at hgt
  have hle : Multiset.replicate 2 a ≤ p.parts := Multiset.le_count_iff_replicate_le.mp hgt
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have htc : 2 ≤ t.card := by
    have := congrArg Multiset.card ht; simp at this; omega
  obtain ⟨b, t₁, rfl⟩ := multiset_exists_cons (by omega : 0 < t.card)
  obtain ⟨c, t₂, rfl⟩ := multiset_exists_cons (by simp at htc; omega : 0 < t₁.card)
  have h4 : (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0 : Multiset ℕ) ≤ p.parts := by
    rw [ht]
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
               Multiset.zero_add, Multiset.cons_le_cons_iff]
    exact Multiset.zero_le t₂
  have hpm : (Multiset.powersetCard 3 (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0)).map Multiset.prod ≤ pre 3 p :=
    Multiset.map_le_map (Multiset.powersetCard_mono 3 h4)
  have hcomp : Multiset.replicate 2 (a * (b * c)) ≤
      (Multiset.powersetCard 3 (a ::ₘ a ::ₘ b ::ₘ c ::ₘ 0)).map Multiset.prod := by
    rw [Multiset.le_iff_count]
    intro y
    simp only [Multiset.powersetCard_cons, Multiset.powersetCard_zero_right,
               Multiset.powersetCard_zero_left, Multiset.map_add, Multiset.map_map,
               Multiset.map_singleton, Multiset.zero_add,
               Multiset.prod_cons, Multiset.prod_zero, mul_one,
               Function.comp_def, Multiset.count_add, Multiset.count_singleton]
    by_cases hy : y = a * (b * c)
    · subst hy; simp; omega
    · rw [Multiset.count_replicate]; simp only [Ne.symm hy, ↓reduceIte]; omega
  have hc2 : 2 ≤ (pre 3 p).count (a * (b * c)) :=
    Multiset.le_count_iff_replicate_le.mpr (hcomp.trans hpm)
  have hc1 : (pre 3 p).count (a * (b * c)) ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd _
  omega

lemma not_forbidden4_of_nodup_pre3 {n : ℕ} {p : Nat.Partition n}
    (hc : 5 ≤ p.parts.card) (hndp : p.parts.Nodup) (hnd : (pre 3 p).Nodup)
    {a b c d : ℕ} (ha : a ∈ p.parts) (hb : b ∈ p.parts) (hc' : c ∈ p.parts) (hd : d ∈ p.parts)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a * d ≠ b * c := by
  intro heq
  let F : Finset ℕ := ⟨p.parts, hndp⟩
  have hFcard : 5 ≤ F.card := hc
  let Q : Finset ℕ := {a, b, c, d}
  have hQsub : Q ⊆ F := by
    intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc'
    · exact hd
  have hQcard : Q.card = 4 := by
    simp [Q, hab, hac, had, hbc, hbd, hcd]
  have hdiff : (F \ Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 := Finset.card_sdiff_add_card_eq_card hQsub
    rw [hemp, Finset.card_empty, zero_add, hQcard] at h1
    omega
  obtain ⟨e, he⟩ := hdiff
  rw [Finset.mem_sdiff] at he
  have heF : e ∈ p.parts := he.1
  have hea : e ≠ a := fun h => he.2 (by simp [Q, h])
  have heb : e ≠ b := fun h => he.2 (by simp [Q, h])
  have hec : e ≠ c := fun h => he.2 (by simp [Q, h])
  have hed : e ≠ d := fun h => he.2 (by simp [Q, h])
  let s₁ : Multiset ℕ := a ::ₘ d ::ₘ e ::ₘ 0
  let s₂ : Multiset ℕ := b ::ₘ c ::ₘ e ::ₘ 0
  have hs₁ : s₁ ∈ p.parts.powersetCard 3 := by
    rw [Multiset.mem_powersetCard]
    refine ⟨?_, by simp [s₁]⟩
    rw [Multiset.le_iff_subset (by simp [s₁, had, hea.symm, hed.symm])]
    intro x hx
    simp only [s₁, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hs₂ : s₂ ∈ p.parts.powersetCard 3 := by
    rw [Multiset.mem_powersetCard]
    refine ⟨?_, by simp [s₂]⟩
    rw [Multiset.le_iff_subset (by simp [s₂, hbc, heb.symm, hec.symm])]
    intro x hx
    simp only [s₂, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hne : s₁ ≠ s₂ := by
    intro h
    have : a ∈ s₂ := h ▸ (by simp [s₁])
    simp only [s₂, Multiset.mem_cons, Multiset.notMem_zero, or_false] at this
    rcases this with rfl | rfl | rfl
    · exact hab rfl
    · exact hac rfl
    · exact hea rfl
  have hprod : s₁.prod = s₂.prod := by
    simp only [s₁, s₂, Multiset.prod_cons, Multiset.prod_zero, mul_one]
    linarith [show a * (d * e) = (a * d) * e by ring, show b * (c * e) = (b * c) * e by ring,
              congrArg (· * e) heq]
  have h2 : s₁ ::ₘ s₂ ::ₘ 0 ≤ p.parts.powersetCard 3 := by
    rw [Multiset.le_iff_subset (by simp [hne])]
    intro x hx
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  have hm2 : Multiset.replicate 2 s₁.prod ≤ pre 3 p := by
    have := Multiset.map_le_map (f := Multiset.prod) h2
    simpa [pre, hprod, Multiset.replicate_succ, Multiset.replicate_zero] using this
  have hc2 : 2 ≤ (pre 3 p).count s₁.prod := Multiset.le_count_iff_replicate_le.mpr hm2
  have hc1 : (pre 3 p).count s₁.prod ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd _
  omega

/-- Every non-strict 3-part partition of `n` has a unique repeated element `x ∈ [1, (n-1)/2]`
with parts `{x, x, n - 2x}`. -/
lemma nonstrict_three_parts_eq {n : ℕ} {p : Nat.Partition n}
    (hc : p.parts.card = 3) (hnd : ¬ p.parts.Nodup) :
    ∃ x, 1 ≤ x ∧ 2 * x < n ∧ p.parts = x ::ₘ x ::ₘ (n - 2 * x) ::ₘ 0 := by
  have hex : ∃ x, 2 ≤ p.parts.count x := by
    by_contra h
    push Not at h
    exact hnd (Multiset.nodup_iff_count_le_one.mpr fun x => Nat.lt_succ_iff.mp (h x))
  obtain ⟨x, hx⟩ := hex
  have hle : Multiset.replicate 2 x ≤ p.parts := Multiset.le_count_iff_replicate_le.mp hx
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have htc : t.card = 1 := by
    have := congrArg Multiset.card ht; simp [hc] at this; omega
  obtain ⟨y, rfl⟩ := Multiset.card_eq_one.mp htc
  have hsum : x + x + y = n := by
    have := congrArg Multiset.sum ht
    simp [p.parts_sum] at this
    omega
  have hxpos : 0 < x := p.parts_pos (Multiset.mem_of_le hle (by simp))
  have hypos : 0 < y := p.parts_pos (by rw [ht]; simp)
  refine ⟨x, hxpos, by omega, ?_⟩
  rw [ht]
  have hy : y = n - 2 * x := by omega
  subst hy
  simp [Multiset.replicate_succ, Multiset.replicate_zero]

/-- Exact identity `1 + #{3-part partitions of n} = #{strict partitions of n with ≤ 3 parts}`
for all `n ≥ 3`. -/
lemma card_len_three_add_one_eq_card_distincts_le_three {n : ℕ} (hn : 3 ≤ n) :
    1 + ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = 3)).card =
      ((Nat.Partition.distincts n).filter (fun p => p.parts.card ≤ 3)).card := by
  set P3 := (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = 3)
  set D := Nat.Partition.distincts n
  have hP3split : P3.card = (P3.filter (fun p => p.parts.Nodup)).card +
      (P3.filter (fun p => ¬ p.parts.Nodup)).card :=
    (Finset.card_filter_add_card_filter_not (s := P3) (fun p => p.parts.Nodup)).symm
  have hDsplit : (D.filter (fun p => p.parts.card ≤ 3)).card =
      (D.filter (fun p => p.parts.card = 1)).card +
      (D.filter (fun p => p.parts.card = 2)).card +
      (D.filter (fun p => p.parts.card = 3)).card := by
    have h123 : D.filter (fun p => p.parts.card ≤ 3) =
        (D.filter (fun p => p.parts.card = 1) ∪ D.filter (fun p => p.parts.card = 2)) ∪
        D.filter (fun p => p.parts.card = 3) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hp, hle⟩
        have hpos : 0 < p.parts.card := by
          by_contra h0
          have hc0 : p.parts = 0 := Multiset.card_eq_zero.mp (by omega)
          have hsum := p.parts_sum
          rw [hc0, Multiset.sum_zero] at hsum; omega
        have hcases : p.parts.card = 1 ∨ p.parts.card = 2 ∨ p.parts.card = 3 := by omega
        rcases hcases with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · exact Or.inl (Or.inr ⟨hp, h2⟩)
        · exact Or.inr ⟨hp, h3⟩
      · rintro ((⟨hp, h⟩ | ⟨hp, h⟩) | ⟨hp, h⟩) <;> exact ⟨hp, by omega⟩
    rw [h123, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2; omega
    · rw [Finset.disjoint_left]; intro p hp12 hp3
      simp only [Finset.mem_union, Finset.mem_filter] at hp12 hp3
      rcases hp12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hD1 : (D.filter (fun p => p.parts.card = 1)).card = 1 := by
    let p1 : Nat.Partition n := ⟨{n}, by simp; omega, by simp⟩
    have hsing : D.filter (fun p => p.parts.card = 1) = {p1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton, D, mem_distincts_iff]
      constructor
      · rintro ⟨_, hc1⟩
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
        have hsum := p.parts_sum
        rw [ha, Multiset.sum_singleton] at hsum
        cases p; simp only [p1, Nat.Partition.mk.injEq]; exact ha.trans (by rw [hsum])
      · rintro rfl; simp [p1]
    rw [hsing, Finset.card_singleton]
  have hD3 : (P3.filter (fun p => p.parts.Nodup)).card =
      (D.filter (fun p => p.parts.card = 3)).card := by
    congr 1; ext p
    simp [P3, D, mem_distincts_iff, and_comm]
  -- Biject both `P3.filter (¬Nodup)` and `D.filter (card = 2)` with `I := Finset.Icc 1 ((n - 1) / 2)`.
  set I := Finset.Icc 1 ((n - 1) / 2)
  have hD2_L : (P3.filter (fun p => ¬ p.parts.Nodup)).card = I.card := by
    symm
    refine Finset.card_bij
      (fun x hx => ⟨x ::ₘ x ::ₘ (n - 2 * x) ::ₘ 0, by
        intro y hy
        simp only [I, Finset.mem_Icc] at hx
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> omega, by
        simp only [I, Finset.mem_Icc] at hx
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]; omega⟩)
      ?_ ?_ ?_
    · intro x hx
      simp only [I, Finset.mem_Icc] at hx
      simp only [Finset.mem_filter, P3, Finset.mem_univ, true_and]
      refine ⟨by simp, ?_⟩
      intro hnd
      have h2 : 2 ≤ (x ::ₘ x ::ₘ (n - 2 * x) ::ₘ 0 : Multiset ℕ).count x := by simp
      have h1 : (x ::ₘ x ::ₘ (n - 2 * x) ::ₘ 0 : Multiset ℕ).count x ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hnd x
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      have hparts : (x₁ ::ₘ x₁ ::ₘ (n - 2 * x₁) ::ₘ 0 : Multiset ℕ) =
          x₂ ::ₘ x₂ ::ₘ (n - 2 * x₂) ::ₘ 0 := congrArg Nat.Partition.parts h
      have hcnt : (x₂ ::ₘ x₂ ::ₘ (n - 2 * x₂) ::ₘ 0 : Multiset ℕ).count x₁ ≥ 2 := by
        rw [← hparts]; simp
      by_contra hne
      have hcnt2 : (x₂ ::ₘ x₂ ::ₘ (n - 2 * x₂) ::ₘ 0 : Multiset ℕ).count x₁ ≤ 1 := by
        rw [Multiset.count_cons_of_ne hne, Multiset.count_cons_of_ne hne, Multiset.count_cons,
            Multiset.count_zero]
        split_ifs <;> omega
      omega
    · intro p hp
      simp only [Finset.mem_filter, P3, Finset.mem_univ, true_and] at hp
      obtain ⟨x, hx1, hx2, hparts⟩ := nonstrict_three_parts_eq hp.1 hp.2
      refine ⟨x, by simp [I]; omega, ?_⟩
      cases p; simp only [Nat.Partition.mk.injEq]; exact hparts.symm
  have hD2_R : (D.filter (fun p => p.parts.card = 2)).card = I.card := by
    symm
    refine Finset.card_bij
      (fun x hx => ⟨x ::ₘ (n - x) ::ₘ 0, by
        intro y hy
        simp only [I, Finset.mem_Icc] at hx
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
        rcases hy with rfl | rfl <;> omega, by
        simp only [I, Finset.mem_Icc] at hx
        simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]; omega⟩)
      ?_ ?_ ?_
    · intro x hx
      simp only [I, Finset.mem_Icc] at hx
      simp only [Finset.mem_filter, D, mem_distincts_iff]
      refine ⟨?_, by simp⟩
      simp [Multiset.nodup_cons]
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [I, Finset.mem_Icc] at hx₁ hx₂
      have hparts : (x₁ ::ₘ (n - x₁) ::ₘ 0 : Multiset ℕ) = x₂ ::ₘ (n - x₂) ::ₘ 0 :=
        congrArg Nat.Partition.parts h
      have hmem : x₁ ∈ (x₂ ::ₘ (n - x₂) ::ₘ 0 : Multiset ℕ) := by rw [← hparts]; simp
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rcases hmem with rfl | hEq
      · rfl
      · omega
    · intro p hp
      simp only [Finset.mem_filter, D, mem_distincts_iff] at hp
      obtain ⟨a, t, ht⟩ := multiset_exists_cons (by omega : 0 < p.parts.card)
      have htc : t.card = 1 := by
        have := congrArg Multiset.card ht; simp [hp.2] at this; omega
      obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp htc
      have hsum : a + b = n := by
        have := congrArg Multiset.sum ht; simp [p.parts_sum] at this; exact this.symm
      have hab : a ≠ b := by
        have hnd := hp.1
        rw [ht] at hnd
        simpa using hnd
      have hapos : 0 < a := p.parts_pos (by rw [ht]; simp)
      have hbpos : 0 < b := p.parts_pos (by rw [ht]; simp)
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨a, by simp [I]; omega, ?_⟩
        cases p; simp only [Nat.Partition.mk.injEq] at ht ⊢
        rw [ht, show n - a = b by omega]; rfl
      · refine ⟨b, by simp [I]; omega, ?_⟩
        cases p; simp only [Nat.Partition.mk.injEq] at ht ⊢
        rw [ht, show n - b = a by omega]
        exact Multiset.cons_swap b a 0
  omega

/-- Clean upper bound: for all `n ≥ 3`, `distinctCount 3 n` is bounded by the number of strict
partitions of `n` whose `pre 3` is nodup whenever they have at least 4 parts (with NO `+ 1 + p₃(n)`
error term!). -/
theorem distinctCount_three_le_good_strict {n : ℕ} (hn : 3 ≤ n) :
    distinctCount 3 n ≤
      ((Nat.Partition.distincts n).filter (fun p => 4 ≤ p.parts.card → (pre 3 p).Nodup)).card := by
  unfold distinctCount
  rw [show {m : Multiset ℕ | (∃ p : Nat.Partition n, pre 3 p = m) ∧ m.Nodup} =
      ↑(((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter Multiset.Nodup) from by
    ext m; simp]
  rw [Set.ncard_coe_finset]
  set T := ((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter Multiset.Nodup
  -- Partition T by m.card = 0, m.card = 1, m.card ≥ 2 (equivalently p.parts.card < 3, = 3, ≥ 4)
  set P3 := (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = 3)
  set D := Nat.Partition.distincts n
  set D4 := D.filter (fun p => 4 ≤ p.parts.card ∧ (pre 3 p).Nodup)
  have hsub : T ⊆ ({(0 : Multiset ℕ)} ∪ P3.image (pre 3)) ∪ D4.image (pre 3) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_image] at hm
    rcases hm with ⟨⟨p, _, rfl⟩, hnd⟩
    by_cases h4 : 4 ≤ p.parts.card
    · apply Finset.mem_union_right
      apply Finset.mem_image_of_mem
      simp only [D4, D, Finset.mem_filter, mem_distincts_iff]
      exact ⟨nodup_parts_of_nodup_pre3 h4 hnd, h4, hnd⟩
    · apply Finset.mem_union_left
      by_cases h3 : p.parts.card = 3
      · apply Finset.mem_union_right
        exact Finset.mem_image_of_mem _ (by simp [P3, h3])
      · apply Finset.mem_union_left
        rw [Finset.mem_singleton]
        unfold pre
        have hempty : p.parts.powersetCard 3 = 0 :=
          Multiset.card_eq_zero.mp (by rw [Multiset.card_powersetCard, Nat.choose_eq_zero_of_lt (by omega)])
        rw [hempty, Multiset.map_zero]
  have hle1 : T.card ≤ 1 + P3.card + D4.card := by
    calc T.card
        ≤ (({(0 : Multiset ℕ)} ∪ P3.image (pre 3)) ∪ D4.image (pre 3)).card := Finset.card_le_card hsub
      _ ≤ ({(0 : Multiset ℕ)} ∪ P3.image (pre 3)).card + (D4.image (pre 3)).card := Finset.card_union_le _ _
      _ ≤ ({(0 : Multiset ℕ)} : Finset (Multiset ℕ)).card + (P3.image (pre 3)).card + (D4.image (pre 3)).card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + P3.card + D4.card := by
          simp only [Finset.card_singleton]
          gcongr
          · exact Finset.card_image_le
          · exact Finset.card_image_le
  have hsplit : (D.filter (fun p => 4 ≤ p.parts.card → (pre 3 p).Nodup)).card =
      (D.filter (fun p => p.parts.card ≤ 3)).card + D4.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_union, D4]
      constructor
      · rintro ⟨hp, himp⟩
        by_cases h4 : 4 ≤ p.parts.card
        · exact Or.inr ⟨hp, h4, himp h4⟩
        · exact Or.inl ⟨hp, by omega⟩
      · rintro (⟨hp, hle3⟩ | ⟨hp, _, hnd⟩)
        · exact ⟨hp, fun h4 => by omega⟩
        · exact ⟨hp, fun _ => hnd⟩
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, D4] at h1 h2; omega
  rw [hsplit, ← card_len_three_add_one_eq_card_distincts_le_three hn]
  exact hle1

/- Splitting strict partitions by a finite set `A : Finset ℕ` -/

/-- Number of strict partitions of `n` avoiding all elements of `A`. -/
def qAvoid (A : Finset ℕ) (n : ℕ) : ℕ :=
  ((Nat.Partition.distincts n).filter (fun p => ∀ a ∈ A, a ∉ p.parts)).card

lemma qAvoid_empty (n : ℕ) : qAvoid ∅ n = q n := by
  simp [qAvoid, q]

/-- 1-step deconvolution identity for `qAvoid`. -/
lemma qAvoid_insert {A : Finset ℕ} {a : ℕ} (ha0 : 0 < a) (haA : a ∉ A) (n : ℕ) :
    qAvoid A n = qAvoid (insert a A) n + if a ≤ n then qAvoid (insert a A) (n - a) else 0 := by
  unfold qAvoid
  set S := (Nat.Partition.distincts n).filter (fun p => ∀ x ∈ A, x ∉ p.parts)
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun p => a ∉ p.parts)]
  congr 1
  · congr 1; ext p
    simp [S, Finset.mem_insert, forall_eq_or_imp, and_comm, and_left_comm]
  · simp only [not_not]
    split_ifs with han
    · refine Finset.card_bij
        (fun p hp => ⟨p.parts.erase a, fun {y} hy => p.parts_pos (Multiset.mem_of_mem_erase hy), by
          simp only [Finset.mem_filter, S, mem_distincts_iff] at hp
          have hsum := Multiset.sum_erase hp.2
          rw [p.parts_sum] at hsum; omega⟩)
        ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, S, mem_distincts_iff] at hp
        simp only [Finset.mem_filter, mem_distincts_iff, Finset.mem_insert, forall_eq_or_imp]
        refine ⟨hp.1.1.erase a, ?_, fun x hx hmem => hp.1.2 x hx (Multiset.mem_of_mem_erase hmem)⟩
        intro hmem
        have hcnt := Multiset.nodup_iff_count_le_one.mp hp.1.1 a
        have h1 : 1 ≤ (p.parts.erase a).count a := Multiset.count_pos.mpr hmem
        rw [Multiset.count_erase_self] at h1
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, S] at hp₁ hp₂
        have he : p₁.parts.erase a = p₂.parts.erase a := congrArg Nat.Partition.parts heq
        have hp : p₁.parts = p₂.parts := by
          rw [← Multiset.cons_erase hp₁.2, ← Multiset.cons_erase hp₂.2, he]
        cases p₁; cases p₂; simp only [Nat.Partition.mk.injEq]; exact hp
      · intro r hr
        simp only [Finset.mem_filter, mem_distincts_iff, Finset.mem_insert, forall_eq_or_imp] at hr
        refine ⟨⟨a ::ₘ r.parts, fun {y} hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · exact ha0
          · exact r.parts_pos hy, by simp [r.parts_sum, han]⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, S, mem_distincts_iff]
          refine ⟨⟨Multiset.nodup_cons.mpr ⟨hr.2.1, hr.1⟩, fun x hx hmem => ?_⟩,
                  Multiset.mem_cons_self a r.parts⟩
          rcases Multiset.mem_cons.mp hmem with rfl | hmem
          · exact haA hx
          · exact hr.2.2 x hx hmem
        · cases r; simp only [Multiset.erase_cons_head]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hmem
      have hle : a ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
      rw [p.parts_sum] at hle
      omega

lemma finset_sum_id_eq_val_sum (S : Finset ℕ) : S.sum id = S.val.sum := by
  show (S.val.map id).sum = S.val.sum
  rw [Multiset.map_id]

lemma multiset_sum_le_of_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.sum_add]; omega

/-- Every strict partition of `n` splits uniquely into `S = p ∩ A` and a strict partition of
`n - S.sum id` avoiding `A`. -/
lemma card_filter_distincts_by_inter (A : Finset ℕ) (hApos : ∀ a ∈ A, 0 < a)
    (P : Finset ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Nat.Partition.distincts n).filter (fun p => P (A.filter (· ∈ p.parts)))).card =
      ∑ S ∈ A.powerset.filter P, if S.sum id ≤ n then qAvoid A (n - S.sum id) else 0 := by
  -- Biject each fiber {p ∈ distincts n | A.filter (· ∈ p.parts) = S} with qAvoid A (n - S.sum id).
  have hfiber : ∀ S ∈ A.powerset,
      ((Nat.Partition.distincts n).filter (fun p => A.filter (· ∈ p.parts) = S)).card =
        if S.sum id ≤ n then qAvoid A (n - S.sum id) else 0 := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    split_ifs with hle
    · unfold qAvoid
      refine Finset.card_bij
        (fun p hp => ⟨p.parts.filter (· ∉ A),
          fun {y} hy => p.parts_pos (Multiset.mem_of_mem_filter hy), by
          simp only [Finset.mem_filter, mem_distincts_iff] at hp
          have hadd := Multiset.filter_add_not (· ∈ A) p.parts
          have hsum := congrArg Multiset.sum hadd
          rw [Multiset.sum_add, p.parts_sum] at hsum
          have hSval : p.parts.filter (· ∈ A) = S.val := by
            rw [← hp.2]
            have hnd : (p.parts.filter (· ∈ A)).Nodup := hp.1.filter _
            apply Multiset.ext.mpr; intro x
            by_cases hx : x ∈ p.parts.filter (· ∈ A)
            · have hx' : x ∈ (A.filter (· ∈ p.parts)).val := by
                simp only [Finset.mem_val, Finset.mem_filter]
                simpa [and_comm] using Multiset.mem_filter.mp hx
              rw [Multiset.count_eq_one_of_mem hnd hx,
                  Multiset.count_eq_one_of_mem (A.filter _).nodup hx']
            · have hx' : x ∉ (A.filter (· ∈ p.parts)).val := by
                intro hm; apply hx
                simp only [Finset.mem_val, Finset.mem_filter] at hm
                exact Multiset.mem_filter.mpr ⟨hm.2, hm.1⟩
              rw [Multiset.count_eq_zero_of_notMem hx, Multiset.count_eq_zero_of_notMem hx']
          rw [hSval] at hsum
          have hSsum : S.val.sum = S.sum id := (finset_sum_id_eq_val_sum S).symm
          omega⟩)
        ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, mem_distincts_iff] at hp
        simp only [Finset.mem_filter, mem_distincts_iff]
        exact ⟨hp.1.filter _, fun a ha hm => (Multiset.mem_filter.mp hm).2 ha⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, mem_distincts_iff] at hp₁ hp₂
        have hf2 : p₁.parts.filter (· ∉ A) = p₂.parts.filter (· ∉ A) :=
          congrArg Nat.Partition.parts heq
        have hf1 : p₁.parts.filter (· ∈ A) = p₂.parts.filter (· ∈ A) := by
          have h1 : (p₁.parts.filter (· ∈ A)).Nodup := hp₁.1.filter _
          have h2 : (p₂.parts.filter (· ∈ A)).Nodup := hp₂.1.filter _
          apply Multiset.ext.mpr; intro x
          have hiff : x ∈ p₁.parts.filter (· ∈ A) ↔ x ∈ p₂.parts.filter (· ∈ A) := by
            simp only [Multiset.mem_filter]
            have he1 := Finset.ext_iff.mp hp₁.2 x
            have he2 := Finset.ext_iff.mp hp₂.2 x
            simp only [Finset.mem_filter] at he1 he2
            tauto
          by_cases hx : x ∈ p₁.parts.filter (· ∈ A)
          · rw [Multiset.count_eq_one_of_mem h1 hx, Multiset.count_eq_one_of_mem h2 (hiff.mp hx)]
          · rw [Multiset.count_eq_zero_of_notMem hx, Multiset.count_eq_zero_of_notMem (mt hiff.mpr hx)]
        have hp : p₁.parts = p₂.parts := by
          rw [← Multiset.filter_add_not (· ∈ A) p₁.parts,
              ← Multiset.filter_add_not (· ∈ A) p₂.parts, hf1, hf2]
        cases p₁; cases p₂; simp only [Nat.Partition.mk.injEq]; exact hp
      · intro r hr
        simp only [Finset.mem_filter, mem_distincts_iff] at hr
        refine ⟨⟨S.val + r.parts, fun {y} hy => by
          rcases Multiset.mem_add.mp hy with hy | hy
          · exact hApos y (hS hy)
          · exact r.parts_pos hy, by
          rw [Multiset.sum_add, r.parts_sum, ← finset_sum_id_eq_val_sum S]; omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_distincts_iff]
          refine ⟨Multiset.nodup_add.mpr ⟨S.nodup, hr.1,
            Multiset.disjoint_left.mpr fun {x} hxS hxr => hr.2 x (hS hxS) hxr⟩, ?_⟩
          ext x
          simp only [Finset.mem_filter, Multiset.mem_add, Finset.mem_val]
          constructor
          · rintro ⟨hxA, hxS | hxr⟩
            · exact hxS
            · exact (hr.2 x hxA hxr).elim
          · intro hxS; exact ⟨hS hxS, Or.inl hxS⟩
        · cases r; simp only [Nat.Partition.mk.injEq]
          dsimp only at hr
          have hSfilt : S.val.filter (· ∉ A) = 0 :=
            Multiset.eq_zero_of_forall_notMem fun x hx =>
              (Multiset.mem_filter.mp hx).2 (hS (Multiset.mem_filter.mp hx).1)
          rw [Multiset.filter_add, hSfilt, zero_add]
          exact Multiset.filter_eq_self.mpr (fun x hx hxA => hr.2 x hxA hx)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp heq
      rw [mem_distincts_iff] at hp
      have hsub : S.val ≤ p.parts := by
        rw [Multiset.le_iff_subset S.nodup]
        intro x hx
        have : x ∈ A.filter (· ∈ p.parts) := heq.symm ▸ hx
        exact (Finset.mem_filter.mp this).2
      have hle' := multiset_sum_le_of_le hsub
      rw [p.parts_sum, ← finset_sum_id_eq_val_sum S] at hle'
      exact hle hle'
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => A.filter (· ∈ p.parts))
      (t := A.powerset.filter P)]
  · apply Finset.sum_congr rfl
    intro S hS
    have hS' : S ∈ A.powerset := (Finset.mem_filter.mp hS).1
    rw [← hfiber S hS']
    congr 1; ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, rfl⟩; exact ⟨hp, rfl⟩
    · rintro ⟨hp, rfl⟩; exact ⟨⟨hp, (Finset.mem_filter.mp hS).2⟩, rfl⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
    exact ⟨Finset.filter_subset _ _, hp.2⟩

lemma q_eq_sum_qAvoid (A : Finset ℕ) (hApos : ∀ a ∈ A, 0 < a) (n : ℕ) :
    q n = ∑ S ∈ A.powerset, if S.sum id ≤ n then qAvoid A (n - S.sum id) else 0 := by
  have h := card_filter_distincts_by_inter A hApos (fun _ => True) n
  simpa [q] using h

/-- Monotonicity of `qAvoid A`: if `A ⊆ [1, M]` and `m` exceeds the sum of `[1, M] \ A`, then
every strict partition of `m` avoiding `A` has a part `> M`, so incrementing its largest part by 1
gives an injection into strict partitions of `m + 1` avoiding `A`. -/
lemma qAvoid_mono {A : Finset ℕ} {M m : ℕ} (hAM : ∀ a ∈ A, a ≤ M)
    (hm : (Finset.Icc 1 M \ A).sum id < m) :
    qAvoid A m ≤ qAvoid A (m + 1) := by
  unfold qAvoid
  -- Map p ↦ (p.parts.erase L) + {L + 1} where L = max(p.parts) > M
  have hne : ∀ p ∈ (Nat.Partition.distincts m).filter (fun p => ∀ a ∈ A, a ∉ p.parts),
      p.parts.toFinset.Nonempty ∧ M < p.parts.toFinset.max' (by
        by_contra hemp
        have h0 : p.parts = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] at hemp; exact hemp
        have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega) := by
    intro p hp
    simp only [Finset.mem_filter, mem_distincts_iff] at hp
    have hnon : p.parts.toFinset.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] at hemp
      have := p.parts_sum; rw [hemp, Multiset.sum_zero] at this; omega
    refine ⟨hnon, ?_⟩
    by_contra hle; push Not at hle
    have hsub : p.parts.toFinset ⊆ Finset.Icc 1 M \ A := by
      intro x hx
      rw [Multiset.mem_toFinset] at hx
      rw [Finset.mem_sdiff, Finset.mem_Icc]
      refine ⟨⟨p.parts_pos hx, ?_⟩, fun hxA => hp.2 x hxA hx⟩
      exact le_trans (Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hx)) hle
    have hsum_le : p.parts.toFinset.sum id ≤ (Finset.Icc 1 M \ A).sum id :=
      Finset.sum_le_sum_of_subset hsub
    have heq : p.parts.toFinset.sum id = p.parts.sum := by
      have htv : p.parts.toFinset.val = p.parts := by
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp.1]
      rw [finset_sum_id_eq_val_sum, htv]
    rw [heq, p.parts_sum] at hsum_le
    omega
  refine Finset.card_le_card_of_injOn
    (fun p =>
      if h : p.parts.toFinset.Nonempty then
        let L := p.parts.toFinset.max' h
        ⟨(L + 1) ::ₘ p.parts.erase L, fun {y} hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          · exact p.parts_pos (Multiset.mem_of_mem_erase hy), by
          have hL : L ∈ p.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ h)
          have hsum := Multiset.sum_erase hL
          rw [p.parts_sum] at hsum
          rw [Multiset.sum_cons]
          omega⟩
      else ⟨{m + 1}, by simp, by simp⟩)
    ?_ ?_
  · intro p hp
    have ⟨hnon, hMlt⟩ := hne p hp
    dsimp only
    split_ifs
    simp only [Finset.mem_coe, Finset.mem_filter, mem_distincts_iff] at hp ⊢
    set L := p.parts.toFinset.max' hnon
    have hLnot : L + 1 ∉ p.parts.erase L := by
      intro hmem
      have h1 : L + 1 ≤ L := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hmem))
      omega
    refine ⟨Multiset.nodup_cons.mpr ⟨hLnot, hp.1.erase L⟩, fun a ha hmem => ?_⟩
    rcases Multiset.mem_cons.mp hmem with rfl | hmem
    · have := hAM (L + 1) ha; omega
    · exact hp.2 a ha (Multiset.mem_of_mem_erase hmem)
  · intro p₁ hp₁ p₂ hp₂ heq
    have ⟨hnon₁, _⟩ := hne p₁ hp₁
    have ⟨hnon₂, _⟩ := hne p₂ hp₂
    dsimp only at heq
    split_ifs at heq
    have hparts : (p₁.parts.toFinset.max' hnon₁ + 1) ::ₘ p₁.parts.erase (p₁.parts.toFinset.max' hnon₁) =
        (p₂.parts.toFinset.max' hnon₂ + 1) ::ₘ p₂.parts.erase (p₂.parts.toFinset.max' hnon₂) :=
      congrArg Nat.Partition.parts heq
    set L₁ := p₁.parts.toFinset.max' hnon₁
    set L₂ := p₂.parts.toFinset.max' hnon₂
    have hL₁_le : L₁ + 1 ≤ L₂ + 1 := by
      have hm1 : L₁ + 1 ∈ (L₂ + 1) ::ₘ p₂.parts.erase L₂ := hparts ▸ Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp hm1 with h | h
      · omega
      · have := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h)); omega
    have hL₂_le : L₂ + 1 ≤ L₁ + 1 := by
      have hm2 : L₂ + 1 ∈ (L₁ + 1) ::ₘ p₁.parts.erase L₁ := hparts.symm ▸ Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.mp hm2 with h | h
      · omega
      · have := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase h)); omega
    have hL : L₁ = L₂ := by omega
    rw [hL] at hparts
    have herase : p₁.parts.erase L₂ = p₂.parts.erase L₂ := by
      simpa [Multiset.cons_inj_right] using hparts
    have hm1 : L₂ ∈ p₁.parts := hL ▸ Multiset.mem_toFinset.mp (Finset.max'_mem _ hnon₁)
    have hm2 : L₂ ∈ p₂.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hnon₂)
    have hp : p₁.parts = p₂.parts := by
      rw [← Multiset.cons_erase hm1, ← Multiset.cons_erase hm2, herase]
    cases p₁; cases p₂; simp only [Nat.Partition.mk.injEq]; exact hp

lemma qAvoid_le_of_le {A : Finset ℕ} {M m₁ m₂ : ℕ} (hAM : ∀ a ∈ A, a ≤ M)
    (hm₁ : (Finset.Icc 1 M \ A).sum id < m₁) (hle : m₁ ≤ m₂) :
    qAvoid A m₁ ≤ qAvoid A m₂ := by
  induction hle with
  | refl => exact le_refl _
  | @step k hk ih => exact ih.trans (qAvoid_mono hAM (lt_of_lt_of_le hm₁ hk))

/-- Key lower bound on `qAvoid A m`: `q m ≤ 2 ^ A.card * qAvoid A m` for `m > A.sum id + ([1,M]\A).sum id`. -/
lemma q_le_two_pow_mul_qAvoid {A : Finset ℕ} {M m : ℕ}
    (hApos : ∀ a ∈ A, 0 < a) (hAM : ∀ a ∈ A, a ≤ M)
    (hm : A.sum id + (Finset.Icc 1 M \ A).sum id < m) :
    q m ≤ 2 ^ A.card * qAvoid A m := by
  rw [q_eq_sum_qAvoid A hApos m]
  calc ∑ S ∈ A.powerset, (if S.sum id ≤ m then qAvoid A (m - S.sum id) else 0)
      ≤ ∑ _S ∈ A.powerset, qAvoid A m := by
        apply Finset.sum_le_sum
        intro S hS
        have hSsub : S ⊆ A := Finset.mem_powerset.mp hS
        have hSsum : S.sum id ≤ A.sum id := Finset.sum_le_sum_of_subset hSsub
        split_ifs with hle
        · exact qAvoid_le_of_le hAM (by omega) (Nat.sub_le m _)
        · omega
    _ = 2 ^ A.card * qAvoid A m := by
        rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]

/-- A finite subset `S ⊆ A` is *bad* if it contains 4 distinct elements `a, b, c, d` with `a * d = b * c`. -/
def HasForb4 (S : Finset ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a * d = b * c

/-- Upper bound for large `n` (`A.sum id < n`) using any sound decidable bad-subset predicate `Bad`. -/
lemma distinctCount_add_bad_le_q {A : Finset ℕ} (hApos : ∀ a ∈ A, 0 < a)
    (Bad : Finset ℕ → Prop) [DecidablePred Bad] (hBadSound : ∀ S, Bad S → HasForb4 S)
    {n : ℕ} (hn3 : 3 ≤ n) (hnA : A.sum id < n) :
    distinctCount 3 n +
      ∑ S ∈ A.powerset.filter Bad, qAvoid A (n - S.sum id) ≤ q n := by
  have h1 := distinctCount_three_le_good_strict hn3
  set D := Nat.Partition.distincts n
  set Good := D.filter (fun p => 4 ≤ p.parts.card → (pre 3 p).Nodup)
  set BadSet := D.filter (fun p => Bad (A.filter (· ∈ p.parts)))
  have hdisj : Disjoint Good BadSet := by
    rw [Finset.disjoint_left]
    intro p hG hB
    simp only [Good, BadSet, Finset.mem_filter, D, mem_distincts_iff] at hG hB
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, heq⟩ := hBadSound _ hB.2
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hc' := (Finset.mem_filter.mp hc).2
    have hd' := (Finset.mem_filter.mp hd).2
    have hexOut : ∃ e ∈ p.parts, e ∉ A := by
      by_contra hall; push Not at hall
      have hsub : p.parts.toFinset ⊆ A := fun x hx => hall x (Multiset.mem_toFinset.mp hx)
      have hsum : p.parts.sum ≤ A.sum id := by
        have htv : p.parts.toFinset.val = p.parts := by
          rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hG.1]
        have : p.parts.toFinset.sum id = p.parts.sum := by rw [finset_sum_id_eq_val_sum, htv]
        rw [← this]; exact Finset.sum_le_sum_of_subset hsub
      rw [p.parts_sum] at hsum; omega
    obtain ⟨e, he, heA⟩ := hexOut
    have hcard5 : 5 ≤ p.parts.card := by
      let Q : Finset ℕ := {a, b, c, d, e}
      have hea : e ≠ a := fun h => heA (h ▸ (Finset.mem_filter.mp ha).1)
      have heb : e ≠ b := fun h => heA (h ▸ (Finset.mem_filter.mp hb).1)
      have hec : e ≠ c := fun h => heA (h ▸ (Finset.mem_filter.mp hc).1)
      have hed : e ≠ d := fun h => heA (h ▸ (Finset.mem_filter.mp hd).1)
      have hQcard : Q.card = 5 := by
        simp [Q, hab, hac, had, hbc, hbd, hcd, hea.symm, heb.symm, hec.symm, hed.symm]
      have hQsub : Q ⊆ p.parts.toFinset := by
        intro x hx
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Multiset.mem_toFinset]
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      have htv : p.parts.toFinset.card = p.parts.card := by
        rw [Multiset.toFinset_card_of_nodup hG.1]
      rw [← htv, ← hQcard]; exact Finset.card_le_card hQsub
    exact not_forbidden4_of_nodup_pre3 hcard5 hG.1 (hG.2 (by omega))
      ha' hb' hc' hd' hab hac had hbc hbd hcd heq
  have hle : Good.card + BadSet.card ≤ q n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hBad : BadSet.card = ∑ S ∈ A.powerset.filter Bad, qAvoid A (n - S.sum id) := by
    rw [card_filter_distincts_by_inter A hApos Bad n]
    apply Finset.sum_congr rfl
    intro S hS
    have hSsub : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hSle : S.sum id ≤ n := le_of_lt (lt_of_le_of_lt (Finset.sum_le_sum_of_subset hSsub) hnA)
    simp only [hSle, ↓reduceIte]
  omega

/-- Upper bound valid for ALL `n ≥ 3` using any sound decidable bad-subset predicate `Bad`. -/
lemma distinctCount_le_good_sum {A : Finset ℕ} (hApos : ∀ a ∈ A, 0 < a)
    (Bad : Finset ℕ → Prop) [DecidablePred Bad] (hBadSound : ∀ S, Bad S → HasForb4 S)
    {n : ℕ} (hn3 : 3 ≤ n) :
    distinctCount 3 n ≤
      (∑ S ∈ A.powerset.filter (fun S => ¬ Bad S),
        if S.sum id ≤ n then qAvoid A (n - S.sum id) else 0) +
      (A.powerset.filter (fun S => Bad S ∧ S.card = 4 ∧ S.sum id = n)).card := by
  have h1 := distinctCount_three_le_good_strict hn3
  set D := Nat.Partition.distincts n
  set Good := D.filter (fun p => 4 ≤ p.parts.card → (pre 3 p).Nodup)
  set G1 := D.filter (fun p => ¬ Bad (A.filter (· ∈ p.parts)))
  set G2 := D.filter (fun p => Bad (A.filter (· ∈ p.parts)) ∧
      (A.filter (· ∈ p.parts)).card = 4 ∧ (A.filter (· ∈ p.parts)).sum id = n)
  have hsub : Good ⊆ G1 ∪ G2 := by
    intro p hp
    simp only [Good, G1, G2, Finset.mem_union, Finset.mem_filter, D, mem_distincts_iff] at hp ⊢
    by_cases hbad : Bad (A.filter (· ∈ p.parts))
    · right
      have hforb := hBadSound _ hbad
      refine ⟨hp.1, hbad, ?_, ?_⟩
      · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, heq⟩ := hforb
        have h4le : 4 ≤ (A.filter (· ∈ p.parts)).card := by
          let Q : Finset ℕ := {a, b, c, d}
          have hQc : Q.card = 4 := by simp [Q, hab, hac, had, hbc, hbd, hcd]
          have hQs : Q ⊆ A.filter (· ∈ p.parts) := by
            intro x hx; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          rw [← hQc]; exact Finset.card_le_card hQs
        have hle_p : (A.filter (· ∈ p.parts)).card ≤ p.parts.card := by
          rw [← Multiset.toFinset_card_of_nodup hp.1]
          exact Finset.card_le_card fun x hx => Multiset.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
        have hlt5 : p.parts.card < 5 := by
          by_contra h5; push Not at h5
          exact not_forbidden4_of_nodup_pre3 h5 hp.1 (hp.2 (by omega))
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
            (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2
            hab hac had hbc hbd hcd heq
        omega
      · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, heq⟩ := hforb
        have h4le : 4 ≤ (A.filter (· ∈ p.parts)).card := by
          let Q : Finset ℕ := {a, b, c, d}
          have hQc : Q.card = 4 := by simp [Q, hab, hac, had, hbc, hbd, hcd]
          have hQs : Q ⊆ A.filter (· ∈ p.parts) := by
            intro x hx; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          rw [← hQc]; exact Finset.card_le_card hQs
        have hlt5 : p.parts.card < 5 := by
          by_contra h5; push Not at h5
          exact not_forbidden4_of_nodup_pre3 h5 hp.1 (hp.2 (by omega))
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
            (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2
            hab hac had hbc hbd hcd heq
        have hsubP : A.filter (· ∈ p.parts) ⊆ p.parts.toFinset :=
          fun x hx => Multiset.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
        have hcardEq : (A.filter (· ∈ p.parts)).card = p.parts.toFinset.card := by
          rw [Multiset.toFinset_card_of_nodup hp.1]
          have := Finset.card_le_card hsubP
          rw [Multiset.toFinset_card_of_nodup hp.1] at this
          omega
        have hEqF : A.filter (· ∈ p.parts) = p.parts.toFinset :=
          Finset.eq_of_subset_of_card_le hsubP (le_of_eq hcardEq.symm)
        rw [hEqF]
        have htv : p.parts.toFinset.val = p.parts := by
          rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp.1]
        rw [finset_sum_id_eq_val_sum, htv, p.parts_sum]
    · exact Or.inl ⟨hp.1, hbad⟩
  have hG1 : G1.card = ∑ S ∈ A.powerset.filter (fun S => ¬ Bad S),
      if S.sum id ≤ n then qAvoid A (n - S.sum id) else 0 :=
    card_filter_distincts_by_inter A hApos (fun S => ¬ Bad S) n
  have hG2 : G2.card = (A.powerset.filter (fun S => Bad S ∧ S.card = 4 ∧ S.sum id = n)).card := by
    rw [card_filter_distincts_by_inter A hApos (fun S => Bad S ∧ S.card = 4 ∧ S.sum id = n) n]
    have hq0 : qAvoid A 0 = 1 := by
      unfold qAvoid
      rw [Finset.filter_true_of_mem (fun p _ a _ ha => by
        have hpos := p.parts_pos ha
        have hle := Multiset.le_sum_of_mem ha
        rw [p.parts_sum] at hle; omega)]
      exact q_zero
    trans ∑ _S ∈ A.powerset.filter (fun S => Bad S ∧ S.card = 4 ∧ S.sum id = n), (1 : ℕ)
    · apply Finset.sum_congr rfl
      intro S hS
      have hSn : S.sum id = n := (Finset.mem_filter.mp hS).2.2.2
      simp only [hSn, le_refl, ↓reduceIte, Nat.sub_self, hq0]
    · simp
  calc distinctCount 3 n
      ≤ Good.card := h1
    _ ≤ (G1 ∪ G2).card := Finset.card_le_card hsub
    _ ≤ G1.card + G2.card := Finset.card_union_le _ _
    _ = _ := by rw [hG1, hG2]

/- Fast subset-sum histogram bridge (`mergeHist` + `histOfList`) -/

def mergeHistAux (k1 v1 : ℕ) (xs : List (ℕ × ℕ))
    (rec : List (ℕ × ℕ) → List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => (k1, v1) :: xs
  | (k2, v2) :: ys =>
    if k1 < k2 then (k1, v1) :: rec ((k2, v2) :: ys)
    else if k2 < k1 then (k2, v2) :: mergeHistAux k1 v1 xs rec ys
    else (k1, v1 + v2) :: rec ys

def mergeHist : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], ys => ys
  | (k1, v1) :: xs, ys => mergeHistAux k1 v1 xs (mergeHist xs) ys

def evalHist (f : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, v) :: xs => v * f k + evalHist f xs

lemma evalHist_append (f : ℕ → ℕ) (xs ys : List (ℕ × ℕ)) :
    evalHist f (xs ++ ys) = evalHist f xs + evalHist f ys := by
  induction xs with
  | nil => simp [evalHist]
  | cons p xs ih => rcases p with ⟨k, v⟩; simp [evalHist, ih, add_assoc]

lemma evalHist_mergeHist (f : ℕ → ℕ) (xs ys : List (ℕ × ℕ)) :
    evalHist f (mergeHist xs ys) = evalHist f xs + evalHist f ys := by
  induction xs generalizing ys with
  | nil => simp [mergeHist, evalHist]
  | cons p xs ih =>
    rcases p with ⟨k1, v1⟩
    simp only [mergeHist]
    induction ys with
    | nil => simp [mergeHistAux, evalHist]
    | cons q ys ihy =>
      rcases q with ⟨k2, v2⟩
      unfold mergeHistAux
      split_ifs with h1 h2
      · simp only [evalHist, ih]; ring
      · simp only [evalHist, ihy]; ring
      · have heq : k1 = k2 := by omega
        subst heq
        simp only [evalHist, ih]; ring

def histOfList (P : List ℕ → Bool) : List ℕ → List ℕ → ℕ → List (ℕ × ℕ)
  | [], acc, s => if P acc then [(s, 1)] else []
  | a :: rest, acc, s =>
    mergeHist (histOfList P rest acc s) (histOfList P rest (a :: acc) (s + a))

lemma sum_powerset_insert {α : Type*} [DecidableEq α] {a : α} {B : Finset α}
    (ha : a ∉ B) (F : Finset α → ℕ) :
    ∑ S ∈ (insert a B).powerset, F S =
      ∑ S ∈ B.powerset, F S + ∑ S ∈ B.powerset, F (insert a S) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · intro S₁ hS₁ S₂ hS₂ heq
    have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
    have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
    have := congrArg (fun T => T.erase a) heq
    simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

lemma list_sum_eq_toFinset_sum {l : List ℕ} (hl : l.Nodup) :
    l.sum = l.toFinset.sum id := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), ih hl.2, id_eq]

lemma evalHist_histOfList_aux (f : ℕ → ℕ) (P : List ℕ → Bool) (Q : Finset ℕ → Bool)
    (hPQ : ∀ l : List ℕ, l.Nodup → P l = Q l.toFinset)
    (L acc : List ℕ) (hL : L.Nodup) (hacc : acc.Nodup) (hdisj : ∀ x ∈ L, x ∉ acc) :
    evalHist f (histOfList P L acc acc.sum) =
      ∑ T ∈ L.toFinset.powerset, if Q (T ∪ acc.toFinset) then f ((T ∪ acc.toFinset).sum id) else 0 := by
  induction L generalizing acc with
  | nil =>
    simp only [histOfList, List.toFinset_nil, Finset.powerset_empty, Finset.sum_singleton,
               Finset.empty_union, hPQ acc hacc, list_sum_eq_toFinset_sum hacc]
    cases Q acc.toFinset <;> simp [evalHist]
  | cons a rest ih =>
    rw [List.nodup_cons] at hL
    have ha_acc : a ∉ acc := hdisj a List.mem_cons_self
    have ha_rest : a ∉ rest.toFinset := by simpa using hL.1
    simp only [histOfList, evalHist_mergeHist]
    rw [show acc.sum + a = (a :: acc).sum by simp [add_comm]]
    rw [ih acc hL.2 hacc (fun x hx => hdisj x (List.mem_cons_of_mem a hx)),
        ih (a :: acc) hL.2 (List.nodup_cons.mpr ⟨ha_acc, hacc⟩) (fun x hx => by
          simp only [List.mem_cons, not_or]
          exact ⟨fun h => hL.1 (h ▸ hx), hdisj x (List.mem_cons_of_mem a hx)⟩)]
    rw [show (a :: rest).toFinset = insert a rest.toFinset from List.toFinset_cons,
        sum_powerset_insert ha_rest]
    congr 1
    apply Finset.sum_congr rfl
    intro T _
    rw [List.toFinset_cons, Finset.insert_union, Finset.union_insert]

lemma evalHist_histOfList (f : ℕ → ℕ) (P : List ℕ → Bool) (Q : Finset ℕ → Bool)
    (hPQ : ∀ l : List ℕ, l.Nodup → P l = Q l.toFinset)
    (L : List ℕ) (hL : L.Nodup) :
    evalHist f (histOfList P L [] 0) =
      ∑ S ∈ L.toFinset.powerset, if Q S then f (S.sum id) else 0 := by
  have h := evalHist_histOfList_aux f P Q hPQ L [] hL List.nodup_nil (fun _ _ => List.not_mem_nil)
  simpa using h

/- ============================================================================
   Section 3: The `σ_odd` recurrence, super-quadratic growth, and ratio bound
   ============================================================================ -/

/-- Sum of odd divisors of `m`. -/
def sigOdd (m : ℕ) : ℕ := ((Nat.divisors m).filter Odd).sum id

lemma sigOdd_le_sq (m : ℕ) : sigOdd m ≤ m ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sigOdd]
  · unfold sigOdd
    calc ((Nat.divisors m).filter Odd).sum id
        ≤ ((Nat.divisors m).filter Odd).sum (fun _ => m) := by
          apply Finset.sum_le_sum
          intro d hd
          exact Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
      _ = ((Nat.divisors m).filter Odd).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Finset.Icc 1 m).card * m := by
          gcongr
          intro d hd
          have hd' := (Finset.mem_filter.mp hd).1
          rw [Finset.mem_Icc]
          exact ⟨Nat.pos_of_mem_divisors hd', Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd')⟩
      _ = m ^ 2 := by
          rw [Nat.card_Icc, show m + 1 - 1 = m by omega, sq]

lemma le_sigOdd_of_odd {m : ℕ} (hm : Odd m) : m ≤ sigOdd m := by
  have hmpos : 0 < m := by rcases hm with ⟨k, rfl⟩; omega
  unfold sigOdd
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl m, ne_of_gt hmpos⟩, hm⟩)

/-- Classical odd-divisor recurrence: `n * q n = ∑ m ∈ Icc 1 n, sigOdd m * q (n - m)`. -/
theorem mul_q_eq_sum_sigOdd (n : ℕ) :
    n * q n = ∑ m ∈ Finset.Icc 1 n, sigOdd m * q (n - m) := by
  rw [q_eq_card_odds]
  -- Double count ∑ p ∈ odds n, p.parts.sum
  have h1 : n * (Nat.Partition.odds n).card = ∑ p ∈ Nat.Partition.odds n, p.parts.sum := by
    rw [Finset.sum_congr rfl (fun p _ => p.parts_sum), Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1]
  -- Rewrite p.parts.sum = ∑ d ∈ (Icc 1 n).filter Odd, d * p.parts.count d
  have hms : ∀ s : Multiset ℕ, (∀ x ∈ s, x ∈ (Finset.Icc 1 n).filter Odd) →
      s.sum = ∑ d ∈ (Finset.Icc 1 n).filter Odd, d * s.count d := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro hmem
      have ha := hmem a (Multiset.mem_cons_self a t)
      rw [Multiset.sum_cons, ih (fun x hx => hmem x (Multiset.mem_cons_of_mem hx))]
      have hsplit : ∑ d ∈ (Finset.Icc 1 n).filter Odd, d * (a ::ₘ t).count d =
          ∑ d ∈ (Finset.Icc 1 n).filter Odd, (d * t.count d + if d = a then d else 0) := by
        apply Finset.sum_congr rfl; intro d _
        rw [Multiset.count_cons]; split_ifs with h
        · subst h; ring
        · ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' _ a]
      simp only [ha, ↓reduceIte, add_comm]
  have hpart_sum : ∀ p ∈ Nat.Partition.odds n,
      p.parts.sum = ∑ d ∈ (Finset.Icc 1 n).filter Odd, d * p.parts.count d := by
    intro p hp
    rw [mem_odds_iff] at hp
    exact hms p.parts fun d hd => Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨p.parts_pos hd, p.parts_sum ▸ Multiset.le_sum_of_mem hd⟩, hp d hd⟩
  rw [Finset.sum_congr rfl hpart_sum, Finset.sum_comm]
  -- For each odd d ∈ [1, n], count p.parts.count d = ∑ j ∈ Icc 1 (n/d), if j ≤ p.parts.count d then 1 else 0
  have hstep : ∀ d ∈ (Finset.Icc 1 n).filter Odd,
      ∑ p ∈ Nat.Partition.odds n, d * p.parts.count d =
        ∑ j ∈ Finset.Icc 1 (n / d), d * q (n - j * d) := by
    intro d hd
    have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdodd : Odd d := (Finset.mem_filter.mp hd).2
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    have hcnt : ∀ p ∈ Nat.Partition.odds n,
        p.parts.count d = ∑ j ∈ Finset.Icc 1 (n / d), if j ≤ p.parts.count d then 1 else 0 := by
      intro p _
      have hle : p.parts.count d ≤ n / d := by
        rw [Nat.le_div_iff_mul_le hdpos]
        have hrep : Multiset.replicate (p.parts.count d) d ≤ p.parts :=
          Multiset.le_count_iff_replicate_le.mp (le_refl _)
        have := multiset_sum_le_of_le hrep
        simpa [p.parts_sum] using this
      rw [← Finset.card_filter,
          show (Finset.Icc 1 (n / d)).filter (· ≤ p.parts.count d) = Finset.Icc 1 (p.parts.count d) from by
            ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
      simp
    rw [Finset.sum_congr rfl hcnt, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j * d ≤ n := by
      have := (Finset.mem_Icc.mp hj).2
      exact (Nat.le_div_iff_mul_le hdpos).mp this
    rw [← Finset.card_filter, q_eq_card_odds]
    -- Bijection between {p ∈ odds n | j ≤ p.parts.count d} and odds (n - j * d)
    refine Finset.card_bij
      (fun p hp => ⟨p.parts - Multiset.replicate j d, fun {y} hy =>
        p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy), by
        have hrep : Multiset.replicate j d ≤ p.parts :=
          Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp).2
        have hadd := Multiset.sub_add_cancel hrep
        have hsum := congrArg Multiset.sum hadd
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
        omega⟩)
      ?_ ?_ ?_
    · intro p hp
      rw [mem_odds_iff]
      intro y hy
      exact (mem_odds_iff.mp (Finset.mem_filter.mp hp).1) y
        (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : Multiset.replicate j d ≤ p₁.parts :=
        Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp₁).2
      have h2 : Multiset.replicate j d ≤ p₂.parts :=
        Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp₂).2
      have hsub : p₁.parts - Multiset.replicate j d = p₂.parts - Multiset.replicate j d :=
        congrArg Nat.Partition.parts heq
      have hp : p₁.parts = p₂.parts := by
        rw [← Multiset.sub_add_cancel h1, ← Multiset.sub_add_cancel h2, hsub]
      cases p₁; cases p₂; simp only [Nat.Partition.mk.injEq]; exact hp
    · intro r hr
      refine ⟨⟨Multiset.replicate j d + r.parts, fun {y} hy => by
        rcases Multiset.mem_add.mp hy with hy | hy
        · rw [Multiset.mem_replicate] at hy; omega
        · exact r.parts_pos hy, by
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, r.parts_sum]; omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_odds_iff]
        refine ⟨fun y hy => ?_, by simp⟩
        rcases Multiset.mem_add.mp hy with hy | hy
        · rw [Multiset.mem_replicate] at hy; exact hy.2 ▸ hdodd
        · exact (mem_odds_iff.mp hr) y hy
      · cases r; simp only [Nat.Partition.mk.injEq]
        ext x; simp
  rw [Finset.sum_congr rfl hstep]
  -- Now reindex ∑_{d odd ≤ n} ∑_{j=1}^{n/d} d * q(n - j*d) = ∑_{m=1}^n (∑_{d odd | m} d) * q(n - m)
  rw [show (∑ m ∈ Finset.Icc 1 n, sigOdd m * q (n - m)) =
      ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ (Nat.divisors m).filter Odd, d * q (n - m) from by
    apply Finset.sum_congr rfl; intro m _; unfold sigOdd; rw [Finset.sum_mul]; simp only [id_eq]]
  -- Express both double sums as sums over the same Finset of pairs (d, m)
  rw [Finset.sum_sigma' ((Finset.Icc 1 n).filter Odd) (fun d => Finset.Icc 1 (n / d))
        (fun d j => d * q (n - j * d)),
      Finset.sum_sigma' (Finset.Icc 1 n) (fun m => (Nat.divisors m).filter Odd)
        (fun m d => d * q (n - m))]
  refine Finset.sum_bij (fun ⟨d, j⟩ _ => ⟨j * d, d⟩) ?_ ?_ ?_ ?_
  · intro ⟨d, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
    have hdpos : 0 < d := h.1.1.1
    have hjle : j * d ≤ n := (Nat.le_div_iff_mul_le hdpos).mp h.2.2
    have hjdpos : 0 < j * d := Nat.mul_pos h.2.1 hdpos
    exact ⟨⟨hjdpos, hjle⟩, ⟨⟨⟨j, mul_comm j d⟩, ne_of_gt hjdpos⟩, h.1.2⟩⟩
  · intro ⟨d₁, j₁⟩ h₁ ⟨d₂, j₂⟩ h₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hm, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h₁
    have : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right h₁.1.1.1 hm
    subst this; rfl
  · intro ⟨m, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at h
    rcases h.2.1.1 with ⟨j, rfl⟩
    have hdpos : 0 < d := Nat.pos_of_mul_pos_right h.1.1
    have hjpos : 0 < j := Nat.pos_of_mul_pos_left h.1.1
    refine ⟨⟨d, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨hdpos, le_trans (Nat.le_mul_of_pos_right d hjpos) h.1.2⟩, h.2.2⟩,
              hjpos, (Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm]; exact h.1.2)⟩
    · simp [mul_comm]
  · intro ⟨d, j⟩ _; rfl

/-- 4-line super-quadratic growth theorem: if `24 * q k ≥ (k + 1)^2 * E` on `[667, 840]`,
then it holds for ALL `n ≥ 667`! -/
theorem super_quadratic_q {E : ℕ}
    (hbase : ∀ k, 667 ≤ k → k ≤ 840 → (k + 1) ^ 2 * E ≤ 24 * q k) :
    ∀ n, 667 ≤ n → (n + 1) ^ 2 * E ≤ 24 * q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hle : n ≤ 840
    · exact hbase n hn hle
    · -- n ≥ 841. Set H = n / 5, t = (H + 1) / 2. Sum odd m = 2k + 1 for k < t.
      set H := n / 5
      set t := (H + 1) / 2
      have hn841 : 841 ≤ n := by omega
      have hHle : n - H ≥ 667 := by omega
      have hsum_odd : ∀ k < t, 2 * k + 1 ≤ H := by intro k hk; omega
      -- From mul_q_eq_sum_sigOdd, keep only odd m = 2k+1 for k < t:
      have h1 : 24 * (n * q n) ≥
          ∑ k ∈ Finset.range t, (2 * k + 1) * (24 * q (n - (2 * k + 1))) := by
        rw [mul_q_eq_sum_sigOdd, Finset.mul_sum]
        calc ∑ k ∈ Finset.range t, (2 * k + 1) * (24 * q (n - (2 * k + 1)))
            ≤ ∑ k ∈ Finset.range t, 24 * (sigOdd (2 * k + 1) * q (n - (2 * k + 1))) := by
              apply Finset.sum_le_sum
              intro k _
              have hso : 2 * k + 1 ≤ sigOdd (2 * k + 1) := le_sigOdd_of_odd ⟨k, rfl⟩
              have : (2 * k + 1) * (24 * q (n - (2 * k + 1))) =
                     24 * ((2 * k + 1) * q (n - (2 * k + 1))) := by ring
              rw [this]; gcongr
          _ = ∑ m ∈ (Finset.range t).image (fun k => 2 * k + 1),
                24 * (sigOdd m * q (n - m)) := by
              rw [Finset.sum_image]
              intro a _ b _ h; dsimp only at h; omega
          _ ≤ ∑ m ∈ Finset.Icc 1 n, 24 * (sigOdd m * q (n - m)) := by
              apply Finset.sum_le_sum_of_subset
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
              rw [Finset.mem_range] at hk
              rw [Finset.mem_Icc]; omega
      have h2 : ∑ k ∈ Finset.range t, (2 * k + 1) * (24 * q (n - (2 * k + 1))) ≥
          t ^ 2 * ((n - H + 1) ^ 2 * E) := by
        have hodd_sum : ∑ k ∈ Finset.range t, (2 * k + 1) = t ^ 2 := by
          clear h1 hbase ih
          induction t with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
        rw [← hodd_sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        have hsub_ge : 667 ≤ n - (2 * k + 1) := by omega
        have hsub_lt : n - (2 * k + 1) < n := by omega
        have hih := ih (n - (2 * k + 1)) hsub_lt hsub_ge
        have hmon : n - H + 1 ≤ n - (2 * k + 1) + 1 := by omega
        have hsq : (n - H + 1) ^ 2 * E ≤ (n - (2 * k + 1) + 1) ^ 2 * E := by gcongr
        exact Nat.mul_le_mul_left (2 * k + 1) (hsq.trans hih)
      have h3 : n * ((n + 1) ^ 2 * E) ≤ t ^ 2 * ((n - H + 1) ^ 2 * E) := by
        rw [← mul_assoc, ← mul_assoc]
        apply Nat.mul_le_mul_right E
        -- Pure integer inequality for n ≥ 841, H = n/5, t = (H+1)/2:
        have ht_ge : 10 * t ≥ n - 4 := by omega
        have hH_le : 5 * (n - H + 1) ≥ 4 * n + 5 := by omega
        -- Multiply both sides by 2500 = 100 * 25:
        have hkey : 2500 * (n * (n + 1) ^ 2) ≤ (10 * t) ^ 2 * (5 * (n - H + 1)) ^ 2 := by
          have hA : (n - 4) ^ 2 ≤ (10 * t) ^ 2 := Nat.pow_le_pow_left ht_ge 2
          have hB : (4 * n + 5) ^ 2 ≤ (5 * (n - H + 1)) ^ 2 := Nat.pow_le_pow_left hH_le 2
          have hAB : (n - 4) ^ 2 * (4 * n + 5) ^ 2 ≤ (10 * t) ^ 2 * (5 * (n - H + 1)) ^ 2 :=
            Nat.mul_le_mul hA hB
          -- Check 2500 * n * (n+1)^2 ≤ (n-4)^2 * (4n+5)^2 for n ≥ 841!
          -- (n-4)^2 * (4n+5)^2 = 16 n^4 - 88 n^3 - ... while 2500 n (n+1)^2 = 2500 n^3 + 5000 n^2 + 2500 n.
          -- For n ≥ 841, 16 n^4 > 13000 n^3 >> 2500 n^3!
          have hpoly : 2500 * (n * (n + 1) ^ 2) ≤ (n - 4) ^ 2 * (4 * n + 5) ^ 2 := by
            zify [show 4 ≤ n by omega]
            nlinarith [sq_nonneg ((n : ℤ) - 841)]
          exact hpoly.trans hAB
        have hfactor : (10 * t) ^ 2 * (5 * (n - H + 1)) ^ 2 = 2500 * (t ^ 2 * (n - H + 1) ^ 2) := by
          ring
        rw [hfactor] at hkey
        exact Nat.le_of_mul_le_mul_left hkey (by omega)
      have h4 : n * ((n + 1) ^ 2 * E) ≤ n * (24 * q n) := by
        calc n * ((n + 1) ^ 2 * E)
            ≤ t ^ 2 * ((n - H + 1) ^ 2 * E) := h3
          _ ≤ 24 * (n * q n) := h2.trans h1
          _ = n * (24 * q n) := by ring
      exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-- Elementary `σ_odd` induction proving `23 * q (n + 1) ≤ 24 * q n` for ALL `n ≥ 418`! -/
theorem ratio_bound_q
    (hE : ∀ n, 667 ≤ n →
      (n + 1) ^ 2 * (23 + ∑ r ∈ Finset.range 418, (23 * q (r + 1) - 24 * q r)) ≤ 24 * q n)
    (hbase : ∀ k, 418 ≤ k → k ≤ 667 → 23 * q (k + 1) ≤ 24 * q k) :
    ∀ n, 418 ≤ n → 23 * q (n + 1) ≤ 24 * q n := by
  set E := 23 + ∑ r ∈ Finset.range 418, (23 * q (r + 1) - 24 * q r)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hle : n ≤ 667
    · exact hbase n hn hle
    · have hn667 : 667 ≤ n := by omega
      -- Goal: 23 * q (n + 1) ≤ 24 * q n. Multiply by (n + 1):
      -- Equivalent to 23 * ((n + 1) * q (n + 1)) ≤ 24 * n * q n + 24 * q n.
      suffices hmul : 23 * ((n + 1) * q (n + 1)) ≤ 24 * (n * q n) + 24 * q n by
        have h1 : (n + 1) * (23 * q (n + 1)) ≤ (n + 1) * (24 * q n) := by linarith
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      rw [mul_q_eq_sum_sigOdd (n + 1), mul_q_eq_sum_sigOdd n, Finset.mul_sum, Finset.mul_sum]
      -- Reindex LHS: m ∈ Icc 1 (n+1) split into m = n+1 and r = n - m ∈ range n!
      have hLHS : ∑ m ∈ Finset.Icc 1 (n + 1), 23 * (sigOdd m * q (n + 1 - m)) =
          23 * sigOdd (n + 1) + ∑ r ∈ Finset.range n, sigOdd (n - r) * (23 * q (r + 1)) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.sub_self, q_zero, mul_one, add_comm]
        congr 1
        refine Finset.sum_bij (fun m _ => n - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
        · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
        · intro r hr; rw [Finset.mem_range] at hr
          refine ⟨n - r, by rw [Finset.mem_Icc]; omega, by omega⟩
        · intro m hm; rw [Finset.mem_Icc] at hm
          have h1 : n - (n - m) = m := by omega
          have h2 : n + 1 - m = (n - m) + 1 := by omega
          rw [h1, h2]; ring
      have hRHS : ∑ m ∈ Finset.Icc 1 n, 24 * (sigOdd m * q (n - m)) =
          ∑ r ∈ Finset.range n, sigOdd (n - r) * (24 * q r) := by
        refine Finset.sum_bij (fun m _ => n - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
        · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
        · intro r hr; rw [Finset.mem_range] at hr
          refine ⟨n - r, by rw [Finset.mem_Icc]; omega, by omega⟩
        · intro m hm; rw [Finset.mem_Icc] at hm
          rw [show n - (n - m) = m by omega]; ring
      rw [hLHS, hRHS]
      -- Compare term-by-term for r ∈ range n:
      -- For r ≥ 418: 23 * q (r + 1) ≤ 24 * q r by IH!
      -- For r < 418: 23 * q (r + 1) ≤ 24 * q r + (23 * q (r + 1) - 24 * q r)!
      have hterm : ∑ r ∈ Finset.range n, sigOdd (n - r) * (23 * q (r + 1)) ≤
          ∑ r ∈ Finset.range n, sigOdd (n - r) * (24 * q r) +
          ∑ r ∈ Finset.range 418, sigOdd (n - r) * (23 * q (r + 1) - 24 * q r) := by
        have hsub : Finset.range 418 ⊆ Finset.range n := Finset.range_mono (by omega)
        rw [← Finset.sum_sdiff hsub (f := fun r => sigOdd (n - r) * (23 * q (r + 1))),
            ← Finset.sum_sdiff hsub (f := fun r => sigOdd (n - r) * (24 * q r))]
        have hhi : ∑ r ∈ Finset.range n \ Finset.range 418, sigOdd (n - r) * (23 * q (r + 1)) ≤
            ∑ r ∈ Finset.range n \ Finset.range 418, sigOdd (n - r) * (24 * q r) := by
          apply Finset.sum_le_sum
          intro r hr
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hr
          exact Nat.mul_le_mul_left _ (ih r hr.1 (by omega))
        have hlo : ∑ r ∈ Finset.range 418, sigOdd (n - r) * (23 * q (r + 1)) ≤
            ∑ r ∈ Finset.range 418, sigOdd (n - r) * (24 * q r) +
            ∑ r ∈ Finset.range 418, sigOdd (n - r) * (23 * q (r + 1) - 24 * q r) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro r _
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (by omega)
        omega
      have htail : 23 * sigOdd (n + 1) +
          ∑ r ∈ Finset.range 418, sigOdd (n - r) * (23 * q (r + 1) - 24 * q r) ≤
          (n + 1) ^ 2 * E := by
        have hso1 : sigOdd (n + 1) ≤ (n + 1) ^ 2 := sigOdd_le_sq (n + 1)
        have hso2 : ∑ r ∈ Finset.range 418, sigOdd (n - r) * (23 * q (r + 1) - 24 * q r) ≤
            ∑ r ∈ Finset.range 418, (n + 1) ^ 2 * (23 * q (r + 1) - 24 * q r) := by
          apply Finset.sum_le_sum
          intro r _
          apply Nat.mul_le_mul_right
          exact (sigOdd_le_sq (n - r)).trans (Nat.pow_le_pow_left (by omega) 2)
        rw [← Finset.mul_sum] at hso2
        dsimp only [E]
        rw [Nat.mul_add]
        have : 23 * sigOdd (n + 1) ≤ (n + 1) ^ 2 * 23 := by
          linarith [Nat.mul_le_mul_left 23 hso1]
        omega
      have hEn := hE n hn667
      omega

/-- Power version of the ratio bound: if `23 * q (k + 1) ≤ 24 * q k` for all `k ≥ 418`,
then `23 ^ d * q (m + d) ≤ 24 ^ d * q m` for all `m ≥ 418`. -/
lemma ratio_pow_q (hratio : ∀ k, 418 ≤ k → 23 * q (k + 1) ≤ 24 * q k) :
    ∀ d m, 418 ≤ m → 23 ^ d * q (m + d) ≤ 24 ^ d * q m := by
  intro d
  induction d with
  | zero => intro m _; simp
  | succ d ih =>
    intro m hm
    have h1 := hratio (m + d) (by omega)
    have h2 := ih m hm
    calc 23 ^ (d + 1) * q (m + (d + 1))
        = 23 ^ d * (23 * q (m + d + 1)) := by rw [← add_assoc]; ring
      _ ≤ 23 ^ d * (24 * q (m + d)) := Nat.mul_le_mul_left _ h1
      _ = 24 * (23 ^ d * q (m + d)) := by ring
      _ ≤ 24 * (24 ^ d * q m) := Nat.mul_le_mul_left 24 h2
      _ = 24 ^ (d + 1) * q m := by ring

/-- Concrete 8-element composite set `A8 = {1, 2, 3, 4, 6, 8, 9, 12}` for `n ≥ 463`. -/
def A8List : List ℕ := [1, 2, 3, 4, 6, 8, 9, 12]
def A8 : Finset ℕ := A8List.toFinset

lemma A8List_nodup : A8List.Nodup := by decide
lemma A8_card : A8.card = 8 := by decide
lemma A8_sum : A8.sum id = 45 := by decide
lemma A8_pos : ∀ a ∈ A8, 0 < a := by decide
lemma A8_le_12 : ∀ a ∈ A8, a ≤ 12 := by decide
lemma A8_comp_sum : (Finset.Icc 1 12 \ A8).sum id = 33 := by decide

def isBad8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (b0 && b1 && b2 && b4) || (b0 && b1 && b3 && b5) || (b0 && b1 && b4 && b7) || (b0 && b2 && b3 && b7) || (b1 && b2 && b3 && b4) || (b1 && b2 && b4 && b6) || (b1 && b2 && b5 && b7) || (b1 && b3 && b4 && b7) || (b2 && b3 && b4 && b5) || (b2 && b3 && b6 && b7) || (b3 && b4 && b5 && b7) || (b4 && b5 && b6 && b7)

def isBad8F (S : Finset ℕ) : Bool :=
  isBad8 (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S)) (decide (4 ∈ S))
    (decide (6 ∈ S)) (decide (8 ∈ S)) (decide (9 ∈ S)) (decide (12 ∈ S))

def isBad8L (l : List ℕ) : Bool :=
  isBad8 (l.contains 1) (l.contains 2) (l.contains 3) (l.contains 4)
    (l.contains 6) (l.contains 8) (l.contains 9) (l.contains 12)

lemma isBad8L_eq (l : List ℕ) : isBad8L l = isBad8F l.toFinset := by
  unfold isBad8L isBad8F
  simp only [List.contains_eq_mem, List.mem_toFinset]

lemma hasForb4_of_isBad8F {S : Finset ℕ} (h : isBad8F S = true) : HasForb4 S := by
  unfold isBad8F isBad8 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  repeat' rcases h with h | h
  · exact ⟨1, h.1.1.1, 2, h.1.1.2, 3, h.1.2, 6, h.2, by decide⟩
  · exact ⟨1, h.1.1.1, 2, h.1.1.2, 4, h.1.2, 8, h.2, by decide⟩
  · exact ⟨1, h.1.1.1, 2, h.1.1.2, 6, h.1.2, 12, h.2, by decide⟩
  · exact ⟨1, h.1.1.1, 3, h.1.1.2, 4, h.1.2, 12, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 3, h.1.1.2, 4, h.1.2, 6, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 3, h.1.1.2, 6, h.1.2, 9, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 3, h.1.1.2, 8, h.1.2, 12, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 4, h.1.1.2, 6, h.1.2, 12, h.2, by decide⟩
  · exact ⟨3, h.1.1.1, 4, h.1.1.2, 6, h.1.2, 8, h.2, by decide⟩
  · exact ⟨3, h.1.1.1, 4, h.1.1.2, 9, h.1.2, 12, h.2, by decide⟩
  · exact ⟨4, h.1.1.1, 6, h.1.1.2, 8, h.1.2, 12, h.2, by decide⟩
  · exact ⟨6, h.1.1.1, 8, h.1.1.2, 9, h.1.2, 12, h.2, by decide⟩

def bad8Hist : List (ℕ × ℕ) := [(12, 1), (15, 2), (16, 1), (18, 1), (20, 3), (21, 4), (22, 2), (23, 1), (24, 5), (25, 3), (26, 2), (27, 3), (28, 4), (29, 4), (30, 6), (31, 4), (32, 4), (33, 5), (34, 4), (35, 4), (36, 5), (37, 3), (38, 3), (39, 3), (40, 2), (41, 2), (42, 2), (43, 1), (44, 1), (45, 1)]

lemma bad8Hist_eq : histOfList isBad8L A8List [] 0 = bad8Hist := by decide

/-- Key arithmetic check on `A8` (verified in kernel in <0.1s via `bad8Hist`). -/
lemma A8_coeff_ineq :
    256 * (24 ^ 2 - 23 ^ 2) * 24 ^ 43 ≤
      ∑ S ∈ A8.powerset.filter (fun S => isBad8F S = true), 23 ^ (S.sum id) * 24 ^ (45 - S.sum id) := by
  have hsum : ∑ S ∈ A8.powerset.filter (fun S => isBad8F S = true), 23 ^ (S.sum id) * 24 ^ (45 - S.sum id) =
      evalHist (fun k => 23 ^ k * 24 ^ (45 - k)) bad8Hist := by
    rw [← bad8Hist_eq, evalHist_histOfList _ isBad8L isBad8F (fun l _ => isBad8L_eq l) A8List A8List_nodup,
        Finset.sum_filter]
    rfl
  rw [hsum]
  decide

/-- Complete proof of `distinctCount 3 n ≤ oddCount 3 n` for ALL `n ≥ 463`, given `ratio_bound_q`! -/
theorem main_ge_463 (hratio : ∀ k, 418 ≤ k → 23 * q (k + 1) ≤ 24 * q k)
    {n : ℕ} (hn : 463 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  refine le_trans ?_ (q_sub_two_le_oddCount (by omega))
  have h1 := distinctCount_add_bad_le_q A8_pos (fun S => isBad8F S = true)
    (fun _ h => hasForb4_of_isBad8F h) (by omega) (by rw [A8_sum]; omega : A8.sum id < n)
  suffices hbad : q n ≤ q (n - 2) +
      ∑ S ∈ A8.powerset.filter (fun S => isBad8F S = true), qAvoid A8 (n - S.sum id) by
    omega
  set K : ℕ := 256 * 23 ^ 2 * 24 ^ 43
  have hKpos : 0 < K := by positivity
  suffices hmul : K * q n ≤ K * q (n - 2) +
      K * ∑ S ∈ A8.powerset.filter (fun S => isBad8F S = true), qAvoid A8 (n - S.sum id) by
    exact Nat.le_of_mul_le_mul_left (by rw [Nat.mul_add]; exact hmul) hKpos
  have hqn : 23 ^ 2 * q n ≤ 24 ^ 2 * q (n - 2) := by
    have := ratio_pow_q hratio 2 (n - 2) (by omega)
    simpa [show n - 2 + 2 = n by omega] using this
  have hL : K * q n ≤ 256 * 24 ^ 2 * 24 ^ 43 * q (n - 2) := by
    calc K * q n
        = 256 * 24 ^ 43 * (23 ^ 2 * q n) := by dsimp only [K]; ring
      _ ≤ 256 * 24 ^ 43 * (24 ^ 2 * q (n - 2)) := Nat.mul_le_mul_left _ hqn
      _ = 256 * 24 ^ 2 * 24 ^ 43 * q (n - 2) := by ring
  have hR : (∑ S ∈ A8.powerset.filter (fun S => isBad8F S = true), 23 ^ (S.sum id) * 24 ^ (45 - S.sum id)) * q (n - 2) ≤
      K * ∑ S ∈ A8.powerset.filter (fun S => isBad8F S = true), qAvoid A8 (n - S.sum id) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    have hSsub : S ⊆ A8 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hSforb : HasForb4 S := hasForb4_of_isBad8F (Finset.mem_filter.mp hS).2
    have hSle45 : S.sum id ≤ 45 := by rw [← A8_sum]; exact Finset.sum_le_sum_of_subset hSsub
    have hSge2 : 2 ≤ S.sum id := by
      obtain ⟨a, ha, b, hb, _, _, _, _, hab, _, _, _, _, _, _⟩ := hSforb
      have h2sub : ({a, b} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2le := Finset.sum_le_sum_of_subset (f := id) h2sub
      rw [Finset.sum_pair hab] at h2le
      have ha1 := A8_pos a (hSsub ha)
      have hb1 := A8_pos b (hSsub hb)
      simp only [id_eq] at h2le
      change 2 ≤ ∑ x ∈ S, x
      omega
    have hns418 : 418 ≤ n - S.sum id := by omega
    have hqav : q (n - S.sum id) ≤ 256 * qAvoid A8 (n - S.sum id) := by
      have := q_le_two_pow_mul_qAvoid A8_pos A8_le_12
        (by rw [A8_sum, A8_comp_sum]; omega : A8.sum id + (Finset.Icc 1 12 \ A8).sum id < n - S.sum id)
      simpa [A8_card] using this
    have hrat : 23 ^ (S.sum id - 2) * q (n - 2) ≤ 24 ^ (S.sum id - 2) * q (n - S.sum id) := by
      have htmp := ratio_pow_q hratio (S.sum id - 2) (n - S.sum id) hns418
      rw [show n - S.sum id + (S.sum id - 2) = n - 2 by omega] at htmp
      exact htmp
    calc 23 ^ S.sum id * 24 ^ (45 - S.sum id) * q (n - 2)
        = 23 ^ 2 * 24 ^ (45 - S.sum id) * (23 ^ (S.sum id - 2) * q (n - 2)) := by
          have : 23 ^ 2 * 23 ^ (S.sum id - 2) = 23 ^ S.sum id := by
            rw [← pow_add, show 2 + (S.sum id - 2) = S.sum id by omega]
          linarith [show 23 ^ 2 * 24 ^ (45 - S.sum id) * (23 ^ (S.sum id - 2) * q (n - 2)) =
            (23 ^ 2 * 23 ^ (S.sum id - 2)) * 24 ^ (45 - S.sum id) * q (n - 2) by ring,
            congrArg (fun z => z * 24 ^ (45 - S.sum id) * q (n - 2)) this]
      _ ≤ 23 ^ 2 * 24 ^ (45 - S.sum id) * (24 ^ (S.sum id - 2) * q (n - S.sum id)) :=
          Nat.mul_le_mul_left _ hrat
      _ = 23 ^ 2 * 24 ^ 43 * q (n - S.sum id) := by
          have : 24 ^ (45 - S.sum id) * 24 ^ (S.sum id - 2) = 24 ^ 43 := by
            rw [← pow_add, show 45 - S.sum id + (S.sum id - 2) = 43 by omega]
          linarith [show 23 ^ 2 * 24 ^ (45 - S.sum id) * (24 ^ (S.sum id - 2) * q (n - S.sum id)) =
            23 ^ 2 * (24 ^ (45 - S.sum id) * 24 ^ (S.sum id - 2)) * q (n - S.sum id) by ring,
            congrArg (fun z => 23 ^ 2 * z * q (n - S.sum id)) this]
      _ ≤ 23 ^ 2 * 24 ^ 43 * (256 * qAvoid A8 (n - S.sum id)) := Nat.mul_le_mul_left _ hqav
      _ = K * qAvoid A8 (n - S.sum id) := by dsimp only [K]; ring
  have hcomb : 256 * 24 ^ 2 * 24 ^ 43 * q (n - 2) ≤
      K * q (n - 2) + (∑ S ∈ A8.powerset.filter (fun S => isBad8F S = true), 23 ^ (S.sum id) * 24 ^ (45 - S.sum id)) * q (n - 2) := by
    have hcoeff : 256 * 24 ^ 2 * 24 ^ 43 ≤
        K + ∑ S ∈ A8.powerset.filter (fun S => isBad8F S = true), 23 ^ (S.sum id) * 24 ^ (45 - S.sum id) := by
      have := A8_coeff_ineq
      dsimp only [K]
      omega
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hcoeff
  exact hL.trans (hcomb.trans (Nat.add_le_add_left hR _))

/- ============================================================================
   Section 4: Pentagonal Recurrence, Certified `qTree` (0..840), and `n ≥ 463`
   ============================================================================ -/

section Pentagonal
open PowerSeries PowerSeries.WithPiTopology Filter

noncomputable def expand2 (F : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if 2 ∣ n then F.coeff (n / 2) else 0

lemma coeff_expand2 (F : ℤ⟦X⟧) (n : ℕ) :
    (expand2 F).coeff n = if 2 ∣ n then F.coeff (n / 2) else 0 := by
  simp [expand2]

lemma expand2_one : expand2 1 = 1 := by
  ext n; rw [coeff_expand2]
  cases n with
  | zero => simp
  | succ m =>
    by_cases h : 2 ∣ m + 1
    · have hne : (m + 1) / 2 ≠ 0 := by rcases h with ⟨k, hk⟩; omega
      simp [h, PowerSeries.coeff_one, hne]
    · simp [h, PowerSeries.coeff_one]

lemma expand2_sub (F G : ℤ⟦X⟧) : expand2 (F - G) = expand2 F - expand2 G := by
  ext n; simp only [map_sub, coeff_expand2]; split_ifs <;> ring

lemma expand2_X_pow (k : ℕ) : expand2 (X ^ k : ℤ⟦X⟧) = X ^ (k * 2) := by
  ext n; rw [coeff_expand2, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  by_cases h : n = k * 2
  · subst h
    have hd : 2 ∣ k * 2 := ⟨k, mul_comm k 2⟩
    simp [hd]
  · split_ifs with hd hdiv
    · exfalso; rcases hd with ⟨m, rfl⟩; omega
    · rfl
    · rfl

lemma expand2_mul (F G : ℤ⟦X⟧) : expand2 (F * G) = expand2 F * expand2 G := by
  ext n
  rw [coeff_expand2, PowerSeries.coeff_mul n (expand2 F) (expand2 G)]
  by_cases hn : 2 ∣ n
  · rcases hn with ⟨m, rfl⟩
    have hdiv : 2 * m / 2 = m := by omega
    simp only [dvd_mul_right, ↓reduceIte, hdiv, PowerSeries.coeff_mul m F G]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.HasAntidiagonal.antidiagonal (2 * m))
        (p := fun x => 2 ∣ x.1 ∧ 2 ∣ x.2)]
    have hzero : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (2 * m)).filter (fun x => ¬ (2 ∣ x.1 ∧ 2 ∣ x.2)),
        (expand2 F).coeff x.1 * (expand2 G).coeff x.2 = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [coeff_expand2, coeff_expand2]
      by_cases h1 : 2 ∣ x.1
      · have h2 : ¬ 2 ∣ x.2 := fun h2 => hx.2 ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun x _ => (x.1 / 2, x.2 / 2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      rcases hx.2.1 with ⟨a, ha⟩; rcases hx.2.2 with ⟨b, hb⟩; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      rcases hx₁.2.1 with ⟨a₁, ha₁⟩; rcases hx₁.2.2 with ⟨b₁, hb₁⟩
      rcases hx₂.2.1 with ⟨a₂, ha₂⟩; rcases hx₂.2.2 with ⟨b₂, hb₂⟩
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro y hy
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      refine ⟨(2 * y.1, 2 * y.2), ?_, by ext <;> simp⟩
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, dvd_mul_right 2 _, dvd_mul_right 2 _⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [coeff_expand2, coeff_expand2]
      simp only [hx.2.1, hx.2.2, ↓reduceIte]
  · simp only [hn, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_expand2, coeff_expand2]
    by_cases h1 : 2 ∣ x.1
    · have h2 : ¬ 2 ∣ x.2 := by
        intro h2; apply hn
        rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
        exact ⟨a + b, by omega⟩
      simp [h2]
    · simp [h1]

lemma expand2_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ⟦X⟧) :
    expand2 (∏ i ∈ s, f i) = ∏ i ∈ s, expand2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expand2_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, expand2_mul, ih]

theorem coeff_q_mul_pentagonal (n : ℕ) :
    ((PowerSeries.mk fun k => (q k : ℤ)) * pentagonalSeries ℤ).coeff n =
      if 2 ∣ n then (pentagonalSeries ℤ).coeff (n / 2) else 0 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hQ : (PowerSeries.mk fun k => (q k : ℤ)) =
      ∏' i, ∑ j ∈ Finset.range 2, (X : ℤ⟦X⟧) ^ ((i + 1) * j) := by
    have h := Nat.Partition.powerSeriesMk_card_countRestricted_eq_tprod ℤ (by decide : 0 < 2)
    simpa [q, Nat.Partition.countRestricted_two] using h
  have hprod : (PowerSeries.mk fun k => (q k : ℤ)) * pentagonalSeries ℤ =
      ∏' i, (1 - (X : ℤ⟦X⟧) ^ ((i + 1) * 2)) := by
    rw [hQ, ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ]
    rw [← (Nat.Partition.multipliable_powerSeriesMk_card_countRestricted ℤ 2).tprod_mul
      (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ)]
    exact tprod_congr (fun i => by simp_rw [pow_mul, geom_sum_mul_neg])
  have hmulti : Multipliable (fun i => (1 - (X : ℤ⟦X⟧) ^ ((i + 1) * 2))) := by
    have hm := (Nat.Partition.multipliable_powerSeriesMk_card_countRestricted ℤ 2).mul
      (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ)
    convert hm using 1; ext i; simp_rw [pow_mul, geom_sum_mul_neg]
  have hev1 : ∀ᶠ s in atTop,
      (∏ i ∈ s, (1 - (X : ℤ⟦X⟧) ^ ((i + 1) * 2))).coeff n =
        ((PowerSeries.mk fun k => (q k : ℤ)) * pentagonalSeries ℤ).coeff n := by
    have hp := hmulti.hasProd
    rw [← hprod, HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hp
    simpa using hp n
  have hev2 : ∀ᶠ s in atTop,
      (∏ i ∈ s, (1 - (X : ℤ⟦X⟧) ^ ((i + 1) * 2))).coeff n =
        if 2 ∣ n then (pentagonalSeries ℤ).coeff (n / 2) else 0 := by
    have h0 := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ (n / 2)
    filter_upwards [h0] with s hs
    have hexp : (∏ i ∈ s, (1 - (X : ℤ⟦X⟧) ^ ((i + 1) * 2))) =
        expand2 (∏ i ∈ s, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) := by
      rw [expand2_finset_prod]
      apply Finset.prod_congr rfl; intro i _
      rw [expand2_sub, expand2_one, expand2_X_pow]
    rw [hexp, coeff_expand2, hs]
  have hev := hev1.and hev2
  obtain ⟨s, hs1, hs2⟩ := hev.exists
  exact hs1.symm.trans hs2

def posPents : List ℕ := [1, 2, 12, 15, 35, 40, 70, 77, 117, 126, 176, 187, 247, 260, 330, 345, 425, 442, 532, 551, 651, 672, 782, 805]
def negPents : List ℕ := [5, 7, 22, 26, 51, 57, 92, 100, 145, 155, 210, 222, 287, 301, 376, 392, 477, 495, 590, 610, 715, 737]
def rhsPosSet : List ℕ := [0, 10, 14, 44, 52, 102, 114, 184, 200, 290, 310, 420, 444, 574, 602, 752, 784]
def rhsNegSet : List ℕ := [2, 4, 24, 30, 70, 80, 140, 154, 234, 252, 352, 374, 494, 520, 660, 690]
def pentIdxList : List ℤ := (List.range 47).map (fun (i : ℕ) => (i : ℤ) - 23)

lemma pentagonal_range_bound {k : ℤ} (h : pentagonal k ≤ 840) : k ∈ pentIdxList := by
  have h2 := two_mul_natCast_pentagonal k
  have hle : k * (3 * k - 1) ≤ 1680 := by omega
  have hlo : -23 ≤ k := by by_contra hlt; push Not at hlt; nlinarith
  have hhi : k ≤ 23 := by by_contra hgt; push Not at hgt; nlinarith
  rw [pentIdxList, List.mem_map]
  refine ⟨(k + 23).toNat, ?_, by omega⟩
  rw [List.mem_range]; omega

lemma pentagonal_coeff_classification (m : ℕ) (hm : m ≤ 840) :
    (pentagonalSeries ℤ).coeff m =
      (if m = 0 then (1 : ℤ) else 0) +
      (if m ∈ negPents then 1 else 0) -
      (if m ∈ posPents then 1 else 0) := by
  by_cases hrange : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hrange
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    have hmem := pentagonal_range_bound hm
    have hall : ∀ k ∈ pentIdxList,
        Int.negOnePow k =
          (if pentagonal k = 0 then (1 : ℤ) else 0) +
          (if pentagonal k ∈ negPents then 1 else 0) -
          (if pentagonal k ∈ posPents then 1 else 0) := by
      simp_rw [pentagonal_def]; decide
    exact hall k hmem
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hrange]
    have h0 : m ≠ 0 := fun h => hrange ⟨0, by simp [pentagonal_def, h]⟩
    have hneg : m ∉ negPents := by
      intro hmem
      have : ∀ x ∈ negPents, ∃ k ∈ pentIdxList, pentagonal k = x := by
        simp_rw [pentagonal_def]; decide
      obtain ⟨k, _, rfl⟩ := this m hmem
      exact hrange ⟨k, rfl⟩
    have hpos : m ∉ posPents := by
      intro hmem
      have : ∀ x ∈ posPents, ∃ k ∈ pentIdxList, pentagonal k = x := by
        simp_rw [pentagonal_def]; decide
      obtain ⟨k, _, rfl⟩ := this m hmem
      exact hrange ⟨k, rfl⟩
    simp [h0, hneg, hpos]

lemma rhs_pentagonal_classification (n : ℕ) (hn : n ≤ 840) :
    (if 2 ∣ n then (pentagonalSeries ℤ).coeff (n / 2) else 0) =
      (if n ∈ rhsPosSet then (1 : ℤ) else 0) - (if n ∈ rhsNegSet then 1 else 0) := by
  rw [pentagonal_coeff_classification (n / 2) (by omega)]
  by_cases hdvd : 2 ∣ n
  · rcases hdvd with ⟨m, rfl⟩
    simp only [dvd_mul_right, ↓reduceIte, show 2 * m / 2 = m by omega]
    have hm420 : m ≤ 420 := by omega
    have hpos_iff : 2 * m ∈ rhsPosSet ↔ m = 0 ∨ m ∈ negPents := by
      constructor
      · intro h
        have : ∀ x ∈ rhsPosSet, x / 2 = 0 ∨ x / 2 ∈ negPents := by decide
        simpa [show 2 * m / 2 = m by omega] using this (2 * m) h
      · rintro (rfl | h)
        · decide
        · have : ∀ x ∈ negPents, x ≤ 420 → 2 * x ∈ rhsPosSet := by decide
          exact this m h hm420
    have hneg_iff : 2 * m ∈ rhsNegSet ↔ m ∈ posPents := by
      constructor
      · intro h
        have : ∀ x ∈ rhsNegSet, x / 2 ∈ posPents := by decide
        simpa [show 2 * m / 2 = m by omega] using this (2 * m) h
      · intro h
        have : ∀ x ∈ posPents, x ≤ 420 → 2 * x ∈ rhsNegSet := by decide
        exact this m h hm420
    have h0neg : 0 ∉ negPents := by decide
    have h0pos : 0 ∉ posPents := by decide
    have hdisj : ∀ x ∈ negPents, x ∉ posPents := by decide
    by_cases hm0 : m = 0
    · subst hm0
      simp only [hpos_iff, hneg_iff, h0neg, h0pos, true_or, ↓reduceIte]; norm_num
    · by_cases hmn : m ∈ negPents
      · have hmp : m ∉ posPents := hdisj m hmn
        simp only [hpos_iff, hneg_iff, hm0, hmn, hmp, or_true, ↓reduceIte]; norm_num
      · by_cases hmp : m ∈ posPents
        · simp only [hpos_iff, hneg_iff, hm0, hmn, hmp, or_self, ↓reduceIte]; norm_num
        · simp only [hpos_iff, hneg_iff, hm0, hmn, hmp, or_self, ↓reduceIte]; norm_num
  · simp only [hdvd, ↓reduceIte]
    have h1 : n ∉ rhsPosSet := fun hm =>
      hdvd ((by decide : ∀ x ∈ rhsPosSet, 2 ∣ x) n hm)
    have h2 : n ∉ rhsNegSet := fun hm =>
      hdvd ((by decide : ∀ x ∈ rhsNegSet, 2 ∣ x) n hm)
    simp [h1, h2]

def sumPentsF (f : ℕ → ℕ) (n : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc => if p ≤ n then sumPentsF f n ps (acc + f (n - p)) else acc

lemma sumPentsF_add (f : ℕ → ℕ) (n : ℕ) (L : List ℕ) (acc : ℕ) :
    sumPentsF f n L acc = acc + sumPentsF f n L 0 := by
  induction L generalizing acc with
  | nil => simp [sumPentsF]
  | cons p ps ih =>
    unfold sumPentsF
    split_ifs
    · rw [ih, ih (0 + f (n - p))]; omega
    · omega

lemma sumPentsF_eq_sum_filter (f : ℕ → ℕ) (n : ℕ) (L : List ℕ)
    (hsort : L.Pairwise (· < ·)) :
    sumPentsF f n L 0 = ∑ p ∈ L.toFinset, if p ≤ n then f (n - p) else 0 := by
  induction L with
  | nil => simp [sumPentsF]
  | cons p ps ih =>
    rw [List.pairwise_cons] at hsort
    unfold sumPentsF
    rw [List.toFinset_cons, Finset.sum_insert (by simp only [List.mem_toFinset]; exact fun h => lt_irrefl p (hsort.1 p h))]
    split_ifs with hpn
    · rw [sumPentsF_add, zero_add, ih hsort.2]
    · symm
      rw [zero_add]
      apply Finset.sum_eq_zero
      intro x hx
      rw [List.mem_toFinset] at hx
      have hpx := hsort.1 x hx
      simp [show ¬ x ≤ n by omega]

lemma posPents_sorted : posPents.Pairwise (· < ·) := by decide
lemma negPents_sorted : negPents.Pairwise (· < ·) := by decide

theorem q_pentagonal_rec_nat {n : ℕ} (hn : n ≤ 840) :
    q n + (if rhsNegSet.contains n then 1 else 0) + sumPentsF q n negPents 0 =
      (if rhsPosSet.contains n then 1 else 0) + sumPentsF q n posPents 0 := by
  have h := coeff_q_mul_pentagonal n
  rw [PowerSeries.coeff_mul, rhs_pentagonal_classification n hn] at h
  have hanti : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      (PowerSeries.mk fun k => (q k : ℤ)).coeff x.1 * (pentagonalSeries ℤ).coeff x.2 =
      ∑ m ∈ Finset.range (n + 1), (q (n - m) : ℤ) * (pentagonalSeries ℤ).coeff m := by
    refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; rw [Finset.mem_range]; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      ext <;> omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨(n - m, m), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [PowerSeries.coeff_mk, show n - x.2 = x.1 by omega]
  rw [hanti] at h
  have hclass : ∑ m ∈ Finset.range (n + 1), (q (n - m) : ℤ) * (pentagonalSeries ℤ).coeff m =
      (q n : ℤ) +
      (∑ p ∈ negPents.toFinset, if p ≤ n then (q (n - p) : ℤ) else 0) -
      (∑ p ∈ posPents.toFinset, if p ≤ n then (q (n - p) : ℤ) else 0) := by
    have h1 : ∀ m ∈ Finset.range (n + 1),
        (q (n - m) : ℤ) * (pentagonalSeries ℤ).coeff m =
          (if m = 0 then (q (n - m) : ℤ) else 0) +
          (if m ∈ negPents then (q (n - m) : ℤ) else 0) -
          (if m ∈ posPents then (q (n - m) : ℤ) else 0) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [pentagonal_coeff_classification m (by omega)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h0 : ∑ m ∈ Finset.range (n + 1), (if m = 0 then (q (n - m) : ℤ) else 0) = (q n : ℤ) := by
      rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0]
      simp
    have hL : ∀ L : List ℕ,
        ∑ m ∈ Finset.range (n + 1), (if m ∈ L then (q (n - m) : ℤ) else 0) =
        ∑ p ∈ L.toFinset, if p ≤ n then (q (n - p) : ℤ) else 0 := by
      intro L
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      apply Finset.sum_congr
      · ext x
        simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, by omega⟩, fun ⟨h2, h1⟩ => ⟨by omega, h2⟩⟩
      · intro _ _; rfl
    rw [h0, hL negPents, hL posPents]
  rw [hclass] at h
  rw [sumPentsF_eq_sum_filter q n negPents negPents_sorted,
      sumPentsF_eq_sum_filter q n posPents posPents_sorted]
  have hmemNeg : (rhsNegSet.contains n = true) ↔ n ∈ rhsNegSet := by simp
  have hmemPos : (rhsPosSet.contains n = true) ↔ n ∈ rhsPosSet := by simp
  zify
  simp only [Int.ofNat_le, hmemNeg, hmemPos]
  split_ifs at h ⊢ <;> linarith

end Pentagonal

inductive T4 where
  | L : ℕ → T4
  | N : T4 → T4 → T4 → T4 → T4

def T4.get (t : T4) (i : ℕ) : ℕ :=
  match t with
  | T4.L v => v
  | T4.N a b c d =>
    match i % 4 with
    | 0 => a.get (i / 4)
    | 1 => b.get (i / 4)
    | 2 => c.get (i / 4)
    | _ => d.get (i / 4)

def qTree : T4 := (T4.N (T4.N (T4.N (T4.N (T4.N (T4.L 1) (T4.L 11784471548) (T4.L 1168225267521350) (T4.L 8749076605552831010)) (T4.N (T4.L 16444) (T4.L 306755232574) (T4.L 12899456450932840) (T4.L 64177630739362781184)) (T4.N (T4.L 4013544) (T4.L 5925456572864) (T4.L 125619132795498490) (T4.L 0)) (T4.N (T4.L 299016608) (T4.L 91117574462854) (T4.L 1098535600829904960) (T4.L 0))) (T4.N (T4.N (T4.L 32) (T4.L 27517053882) (T4.L 2157322897180672) (T4.L 14504346352981572616)) (T4.N (T4.L 77312) (T4.L 659156314788) (T4.L 23039138482617536) (T4.L 0)) (T4.N (T4.L 12769602) (T4.L 11962163400706) (T4.L 218078151295684608) (T4.L 0)) (T4.N (T4.L 786212446) (T4.L 175127734845952) (T4.L 1860799032530519872) (T4.L 0))) (T4.N (T4.N (T4.L 390) (T4.L 62771098024) (T4.L 3948608864043776) (T4.L 23926108358272941056)) (T4.N (T4.L 317788) (T4.L 1392276971520) (T4.L 40841012493194682) (T4.L 0)) (T4.N (T4.L 38328320) (T4.L 23829204869148) (T4.L 376148998849787577) (T4.L 0)) (T4.N (T4.L 1997357056) (T4.L 333001437357056) (T4.L 3134257994575189124) (T4.L 0))) (T4.N (T4.N (T4.L 2910) (T4.L 140148559930) (T4.L 7166026170543674) (T4.L 39277801384630429508)) (T4.N (T4.L 1177438) (T4.L 2893951778822) (T4.L 71876557798503424) (T4.L 0)) (T4.N (T4.L 109420549) (T4.L 46875164062334) (T4.L 644757755612557334) (T4.L 0)) (T4.N (T4.L 4919887992) (T4.L 626759360010788) (T4.L 5250464693454186558) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 2) (T4.L 14600965705) (T4.L 1362997487228740) (T4.L 9932360512443196568)) (T4.N (T4.L 24576) (T4.L 372022512608) (T4.L 14923075060210662) (T4.L 72507187591051510980)) (T4.N (T4.L 5392550) (T4.L 7072211032064) (T4.L 144282528526859520) (T4.L 0)) (T4.N (T4.L 382075868) (T4.L 107396568710144) (T4.L 1253919276271030014) (T4.L 0))) (T4.N (T4.N (T4.L 64) (T4.L 33888946600) (T4.L 2511323045610351) (T4.L 16445300161710121118)) (T4.N (T4.L 111322) (T4.L 795888123110) (T4.L 26602645559925188) (T4.L 0)) (T4.N (T4.L 16893952) (T4.L 14228667481438) (T4.L 250068215026397200) (T4.L 0)) (T4.N (T4.L 995645336) (T4.L 205852257695744) (T4.L 2120971691055349926) (T4.L 0))) (T4.N (T4.N (T4.L 668) (T4.L 76879839744) (T4.L 4586621272457656) (T4.L 27094753342492844032)) (T4.N (T4.L 444793) (T4.L 1674182409148) (T4.L 47071583926240448) (T4.L 0)) (T4.N (T4.L 50042056) (T4.L 28253252977152) (T4.L 430645146174587072) (T4.L 0)) (T4.N (T4.L 2509198528) (T4.L 390406746862530) (T4.L 3567548985831680614) (T4.L 0))) (T4.N (T4.N (T4.L 4582) (T4.L 170774343642) (T4.L 8306687640136410) (T4.L 44426809693814783642)) (T4.N (T4.L 1611388) (T4.L 3466534741118) (T4.L 82695774397715674) (T4.L 0)) (T4.N (T4.L 141231780) (T4.L 55409194944512) (T4.L 737043343444141824) (T4.L 0)) (T4.N (T4.L 6136027874) (T4.L 732986521245024) (T4.L 5968312465039083520) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 6) (T4.L 18062490974) (T4.L 1589330108554312) (T4.L 11272091938497237400)) (T4.N (T4.L 36352) (T4.L 450666531450) (T4.L 17255797469365504) (T4.L 81894643423006213370)) (T4.N (T4.L 7215644) (T4.L 8433553742947) (T4.L 165649975061163336) (T4.L 0)) (T4.N (T4.L 487067746) (T4.L 126495786222432) (T4.L 1430764284784482304) (T4.L 0))) (T4.N (T4.N (T4.L 122) (T4.L 41676826624) (T4.L 2921806794949600) (T4.L 18640233243121488514)) (T4.N (T4.L 159046) (T4.L 959969992704) (T4.L 30703043607660730) (T4.L 0)) (T4.N (T4.L 22272512) (T4.L 16910729229128) (T4.L 286636095757627718) (T4.L 0)) (T4.N (T4.L 1258238720) (T4.L 241806911798586) (T4.L 2416675862823958500) (T4.L 0))) (T4.N (T4.N (T4.L 1113) (T4.L 94036004868) (T4.L 5324921920049402) (T4.L 30673839149670160384)) (T4.N (T4.L 618784) (T4.L 2011182704478) (T4.L 54228403547862276) (T4.L 0)) (T4.N (T4.L 65139008) (T4.L 33472686745954) (T4.L 492846021469767168) (T4.L 0)) (T4.N (T4.L 3146284870) (T4.L 457419491051264) (T4.L 4059364745374757400) (T4.L 0))) (T4.N (T4.N (T4.L 7108) (T4.L 207839472390) (T4.L 9624061385342750) (T4.L 50236179010516854718)) (T4.N (T4.L 2194432) (T4.L 4148565573659) (T4.L 95102573818807520) (T4.L 0)) (T4.N (T4.L 181810744) (T4.L 65448839185792) (T4.L 842223196321956864) (T4.L 0)) (T4.N (T4.L 7639750522) (T4.L 856702428332358) (T4.L 6782078886540527872) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 15) (T4.L 22310691192) (T4.L 1852194376012286) (T4.L 12788494098908438540)) (T4.N (T4.L 53250) (T4.L 545329385792) (T4.L 19943604313103648) (T4.L 0)) (T4.N (T4.L 9617150) (T4.L 10048324132444) (T4.L 190103586642659098) (T4.L 0)) (T4.N (T4.L 619503296) (T4.L 148889123320640) (T4.L 1631965462367952768) (T4.L 0))) (T4.N (T4.N (T4.L 222) (T4.L 51182844672) (T4.L 3397539300701248) (T4.L 21121646442630320388)) (T4.N (T4.L 225585) (T4.L 1156679479970) (T4.L 35419139655812608) (T4.L 0)) (T4.N (T4.L 29264960) (T4.L 20082099930208) (T4.L 328420946087110306) (T4.L 0)) (T4.N (T4.L 1586861606) (T4.L 283855758565430) (T4.L 2752651889078946330) (T4.L 0))) (T4.N (T4.N (T4.L 1816) (T4.L 114872472064) (T4.L 6178849573157632) (T4.L 34715371219095227290)) (T4.N (T4.L 855906) (T4.L 2413675001278) (T4.L 62445675303823360) (T4.L 0)) (T4.N (T4.L 84543782) (T4.L 39626025614146) (T4.L 563814774790762406) (T4.L 0)) (T4.N (T4.L 3937902688) (T4.L 535601069436938) (T4.L 4617429713826630848) (T4.L 0))) (T4.N (T4.N (T4.L 10880) (T4.L 252647294208) (T4.L 11144796852752066) (T4.L 56788773177380333568)) (T4.N (T4.L 2974400) (T4.L 4960262940968) (T4.L 109324087111147520) (T4.L 0)) (T4.N (T4.L 233451098) (T4.L 77251575089318) (T4.L 962056220379782044) (T4.L 0)) (T4.N (T4.L 9496158208) (T4.L 1000704560035328) (T4.L 7704291339075503680) (T4.L 0))))) (T4.N (T4.N (T4.N (T4.N (T4.L 1) (T4.L 12434895064) (T4.L 1214205643293832) (T4.L 9031248611609428978)) (T4.N (T4.L 18200) (T4.L 321945841664) (T4.L 13378670620050080) (T4.L 66167480560136966222)) (T4.N (T4.L 4322816) (T4.L 6193924614094) (T4.L 130050574409982720) (T4.L 0)) (T4.N (T4.L 317984256) (T4.L 94946245905984) (T4.L 1135514750730008498) (T4.L 0))) (T4.N (T4.N (T4.L 38) (T4.L 28991772486) (T4.L 2240962117491470) (T4.L 14967411528498953760)) (T4.N (T4.L 84756) (T4.L 691031243770) (T4.L 23883607699335168) (T4.L 0)) (T4.N (T4.L 13699699) (T4.L 12493440408000) (T4.L 225678472649866304) (T4.L 0)) (T4.N (T4.L 834194700) (T4.L 182361127438194) (T4.L 1922749144567113036) (T4.L 0))) (T4.N (T4.N (T4.L 448) (T4.L 66043042088) (T4.L 4099471332835560) (T4.L 24682412610281394566)) (T4.N (T4.L 345856) (T4.L 1458093818816) (T4.L 42318512747302912) (T4.L 0)) (T4.N (T4.L 40982540) (T4.L 24867441720078) (T4.L 389103956543205484) (T4.L 0)) (T4.N (T4.L 2114965120) (T4.L 346529143303468) (T4.L 3237482242526609435) (T4.L 0))) (T4.N (T4.N (T4.L 3264) (T4.L 147264218618) (T4.L 7435949247529300) (T4.L 40507325232515026318)) (T4.N (T4.L 1274118) (T4.L 3027822257408) (T4.L 74443865946867656) (T4.L 0)) (T4.N (T4.L 116658616) (T4.L 48880168540672) (T4.L 666708477940781056) (T4.L 0)) (T4.N (T4.L 5200062976) (T4.L 651814877431176) (T4.L 5421564354456374560) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 3) (T4.L 15400801856) (T4.L 1416439699443142) (T4.L 10251877366749901978)) (T4.N (T4.L 27130) (T4.L 390334057172) (T4.L 15475586776823052) (T4.L 74749993858959671642)) (T4.N (T4.L 5802008) (T4.L 7391018303854) (T4.L 149356797685522944) (T4.L 0)) (T4.N (T4.L 406072422) (T4.L 111889681043072) (T4.L 1296011538852931584) (T4.L 0))) (T4.N (T4.N (T4.L 76) (T4.L 35692320960) (T4.L 2608327191289920) (T4.L 16969018471958594188)) (T4.N (T4.L 121792) (T4.L 834153664940) (T4.L 27574512158560256) (T4.L 0)) (T4.N (T4.L 18108418) (T4.L 14857542052794) (T4.L 258757435450198016) (T4.L 0)) (T4.N (T4.L 1055852590) (T4.L 214319026883034) (T4.L 2191391358036657966) (T4.L 0))) (T4.N (T4.N (T4.L 760) (T4.L 80860419136) (T4.L 4761231401798354) (T4.L 27949117829248335651)) (T4.N (T4.L 483330) (T4.L 1752890755072) (T4.L 48769012012411666) (T4.L 0)) (T4.N (T4.L 53466624) (T4.L 29478499862528) (T4.L 445433800804233382) (T4.L 0)) (T4.N (T4.L 2655684608) (T4.L 406202130845496) (T4.L 3684730423761609196) (T4.L 0))) (T4.N (T4.N (T4.L 5120) (T4.L 179389964242) (T4.L 8618485338726400) (T4.L 45814169485295430240)) (T4.N (T4.L 1741521) (T4.L 3626048321048) (T4.L 85640270154839880) (T4.L 0)) (T4.N (T4.L 150473568) (T4.L 57768567802880) (T4.L 762064500379931334) (T4.L 0)) (T4.N (T4.L 6482671322) (T4.L 762173517537344) (T4.L 6162297935619707410) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 8) (T4.L 19044644146) (T4.L 1651411233432320) (T4.L 11633785765828776960)) (T4.N (T4.L 40026) (T4.L 472716874732) (T4.L 17892524315337728) (T4.L 0)) (T4.N (T4.L 7755776) (T4.L 8811829129614) (T4.L 171458017675660736) (T4.L 0)) (T4.N (T4.L 517361670) (T4.L 131765175508648) (T4.L 1478660085766970048) (T4.L 0))) (T4.N (T4.N (T4.L 142) (T4.L 43879178240) (T4.L 3034252791967794) (T4.L 19232373720292328568)) (T4.N (T4.L 173682) (T4.L 1005862035461) (T4.L 31821031242764410) (T4.L 0)) (T4.N (T4.L 23853318) (T4.L 17654554915430) (T4.L 296566421243219584) (T4.L 0)) (T4.N (T4.L 1333640710) (T4.L 251711150901902) (T4.L 2496696209705056142) (T4.L 0))) (T4.N (T4.N (T4.L 1260) (T4.L 98872765938) (T4.L 5526916854475456) (T4.L 31638700427605669254)) (T4.N (T4.L 671418) (T4.L 2105220502772) (T4.L 56177664191435968) (T4.L 0)) (T4.N (T4.L 69545358) (T4.L 34917570760097) (T4.L 509721682291305440) (T4.L 0)) (T4.N (T4.L 3328423936) (T4.L 475851671764998) (T4.L 4192347410249609126) (T4.L 0))) (T4.N (T4.N (T4.L 7917) (T4.L 218259394656) (T4.L 9984057165275480) (T4.L 51801198713570368742)) (T4.N (T4.L 2368800) (T4.L 4338469000206) (T4.L 98478285423449690) (T4.L 0)) (T4.N (T4.L 193582642) (T4.L 68223286792200) (T4.L 870734084093744242) (T4.L 0)) (T4.N (T4.L 8067955712) (T4.L 890682769618944) (T4.L 7001942144914244608) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 18) (T4.L 23515017984) (T4.L 1924272018606886) (T4.L 13197808371673868288)) (T4.N (T4.L 58499) (T4.L 571854313990) (T4.L 20677047748880384) (T4.L 0)) (T4.N (T4.L 10327156) (T4.L 10496798204736) (T4.L 196748899676004248) (T4.L 0)) (T4.N (T4.L 657667584) (T4.L 155064887475476) (T4.L 1686446284022472878) (T4.L 0))) (T4.N (T4.N (T4.L 256) (T4.L 53868949522) (T4.L 3527818029248524) (T4.L 21790951389243426816)) (T4.N (T4.L 245920) (T4.L 1211664556454) (T4.L 36704653322667584) (T4.L 0)) (T4.N (T4.L 31316314) (T4.L 20961217816576) (T4.L 339765342786728358) (T4.L 0)) (T4.N (T4.L 1681116852) (T4.L 295434344369603) (T4.L 2843551628300021780) (T4.L 0))) (T4.N (T4.N (T4.L 2048) (T4.L 120742510607) (T4.L 6412408569364172) (T4.L 35804708848435100160)) (T4.N (T4.L 927406) (T4.L 2525925533946) (T4.L 64683184789593504) (T4.L 0)) (T4.N (T4.L 90198446) (T4.L 41328689179000) (T4.L 583064907329563392) (T4.L 0)) (T4.N (T4.L 4163989458) (T4.L 557097521610170) (T4.L 4768295738644494630) (T4.L 0))) (T4.N (T4.N (T4.L 12076) (T4.L 265235325352) (T4.L 11560243860059904) (T4.L 58553713102334907284)) (T4.N (T4.L 3207086) (T4.L 5186152380864) (T4.L 113192589203419858) (T4.L 0)) (T4.N (T4.L 248410816) (T4.L 80511886581728) (T4.L 994532043192721630) (T4.L 0)) (T4.N (T4.L 10024300890) (T4.L 1040243150979584) (T4.L 7953406729485749760) (T4.L 0))))) (T4.N (T4.N (T4.N (T4.N (T4.L 1) (T4.L 13119920928) (T4.L 1261950086684682) (T4.L 9322334643320220726)) (T4.N (T4.L 20132) (T4.L 337864488192) (T4.L 13875264640662318) (T4.L 68217812991142070080)) (T4.N (T4.L 4654670) (T4.L 6474200116480) (T4.L 134634825265397248) (T4.L 0)) (T4.N (T4.L 338104630) (T4.L 98931444061528) (T4.L 1173712027936514172) (T4.L 0))) (T4.N (T4.N (T4.L 46) (T4.L 30542758738) (T4.L 2327763458527114) (T4.L 15444960751575533888)) (T4.N (T4.L 92864) (T4.L 724399192576) (T4.L 24758304784261244) (T4.L 0)) (T4.N (T4.L 14694244) (T4.L 13047636581998) (T4.L 233537790083162880) (T4.L 0)) (T4.N (T4.L 884987529) (T4.L 189885350594524) (T4.L 1986718026414081536) (T4.L 0))) (T4.N (T4.N (T4.L 512) (T4.L 69479740554) (T4.L 4255956706695932) (T4.L 25462143909222909774)) (T4.N (T4.L 376256) (T4.L 1526926715868) (T4.L 43848229368772905) (T4.L 0)) (T4.N (T4.L 43812110) (T4.L 25949643542056) (T4.L 402495304424600520) (T4.L 0)) (T4.N (T4.L 2239229960) (T4.L 360592052080640) (T4.L 3344034896102501494) (T4.L 0))) (T4.N (T4.N (T4.L 3658) (T4.L 154729217536) (T4.L 7715794466060288) (T4.L 41774572681288312388)) (T4.N (T4.L 1378304) (T4.L 3167700044480) (T4.L 77100783387488398) (T4.L 0)) (T4.N (T4.L 124354422) (T4.L 50968570620480) (T4.L 689390307433275250) (T4.L 0)) (T4.N (T4.L 5495597248) (T4.L 677846321430326) (T4.L 5598124234742500050) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 4) (T4.L 16242882560) (T4.L 1471924663429482) (T4.L 10581462784351175488)) (T4.N (T4.L 29927) (T4.L 409518108690) (T4.L 16048070440393280) (T4.L 77060813993993324886)) (T4.N (T4.L 6240974) (T4.L 7723778471936) (T4.L 154605520700705120) (T4.L 0)) (T4.N (T4.L 431513602) (T4.L 116565710254336) (T4.L 1339486589314355090) (T4.L 0))) (T4.N (T4.N (T4.L 89) (T4.L 37588326642) (T4.L 2708985556107624) (T4.L 17509077871744090112)) (T4.N (T4.L 133184) (T4.L 874201606890) (T4.L 28581054887124232) (T4.L 0)) (T4.N (T4.L 19406016) (T4.L 15513418629884) (T4.L 267741895983024278) (T4.L 0)) (T4.N (T4.L 1119555488) (T4.L 223124829910884) (T4.L 2264099687978533120) (T4.L 0))) (T4.N (T4.N (T4.L 864) (T4.L 85040145750) (T4.L 4942326821776384) (T4.L 28829883319018418200)) (T4.N (T4.L 525016) (T4.L 1835186738752) (T4.L 50526240839972434) (T4.L 0)) (T4.N (T4.L 57114844) (T4.L 30755396009352) (T4.L 460719196811917166) (T4.L 0)) (T4.N (T4.L 2810394454) (T4.L 422619971245764) (T4.L 3805680470429448896) (T4.L 0))) (T4.N (T4.N (T4.L 5718) (T4.L 188425979304) (T4.L 8941705531262976) (T4.L 47243995293217932480)) (T4.N (T4.L 1881578) (T4.L 3792683476992) (T4.L 88687226325279894) (T4.L 0)) (T4.N (T4.L 160293888) (T4.L 60225649845546) (T4.L 787916713431721746) (T4.L 0)) (T4.N (T4.L 6848172604) (T4.L 792493021847638) (T4.L 6362458184395157504) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 10) (T4.L 20078303620) (T4.L 1715856596955136) (T4.L 12006848903051575296)) (T4.N (T4.L 44046) (T4.L 495811828759) (T4.L 18552191731392520) (T4.L 0)) (T4.N (T4.L 8334326) (T4.L 9206579974150) (T4.L 177465149261191114) (T4.L 0)) (T4.N (T4.L 549462336) (T4.L 137248188100782) (T4.L 1528125074052808586) (T4.L 0))) (T4.N (T4.N (T4.L 165) (T4.L 46193897032) (T4.L 3150919596233664) (T4.L 19842945189442326528)) (T4.N (T4.L 189586) (T4.L 1053879977632) (T4.L 32978781074283858) (T4.L 0)) (T4.N (T4.L 25540982) (T4.L 18430169607104) (T4.L 306833179901865984) (T4.L 0)) (T4.N (T4.L 1413383026) (T4.L 262010382112696) (T4.L 2579310363879439352) (T4.L 0))) (T4.N (T4.N (T4.L 1426) (T4.L 103949971456) (T4.L 5736388175033294) (T4.L 32633305982989846610)) (T4.N (T4.L 728260) (T4.L 2203522150410) (T4.L 58195383726460416) (T4.L 0)) (T4.N (T4.L 74236384) (T4.L 36423089545254) (T4.L 527162582329148598) (T4.L 0)) (T4.N (T4.L 3520706304) (T4.L 495007377762304) (T4.L 4329595781321881860) (T4.L 0))) (T4.N (T4.N (T4.L 8808) (T4.L 229184682870) (T4.L 10357196663576906) (T4.L 53414010211976077760)) (T4.N (T4.L 2556284) (T4.L 4536808055808) (T4.L 101971105650462730) (T4.L 0)) (T4.N (T4.L 206084096) (T4.L 71112136167457) (T4.L 900189318107640608) (T4.L 0)) (T4.N (T4.L 8519280128) (T4.L 925976612533600) (T4.L 7228786148214174518) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 22) (T4.L 24782061070) (T4.L 1999084582288680) (T4.L 13619957016053893959)) (T4.N (T4.L 64234) (T4.L 599628687918) (T4.L 21436830186242063) (T4.L 0)) (T4.N (T4.L 11086968) (T4.L 10964711585280) (T4.L 203621330385392608) (T4.L 0)) (T4.N (T4.L 698087424) (T4.L 161489982646592) (T4.L 1742707234728607232) (T4.L 0))) (T4.N (T4.N (T4.L 296) (T4.L 56691197084) (T4.L 3662969612954798) (T4.L 22481038651215306112)) (T4.N (T4.L 267968) (T4.L 1269182924648) (T4.L 38035742178524764) (T4.L 0)) (T4.N (T4.L 33504746) (T4.L 21877733480960) (T4.L 351492974258206912) (T4.L 0)) (T4.N (T4.L 1780751883) (T4.L 307472846894368) (T4.L 2937390069092795784) (T4.L 0))) (T4.N (T4.N (T4.L 2304) (T4.L 126902530816) (T4.L 6654582454692416) (T4.L 36927548219271677272)) (T4.N (T4.L 1004544) (T4.L 2643239251488) (T4.L 66999033299436018) (T4.L 0)) (T4.N (T4.L 96214550) (T4.L 43102487785006) (T4.L 602957997120594432) (T4.L 0)) (T4.N (T4.L 4402567324) (T4.L 579434508247040) (T4.L 4923988648388880384) (T4.L 0))) (T4.N (T4.N (T4.L 13394) (T4.L 278430235904) (T4.L 11990808344078336) (T4.L 60372424188321958720)) (T4.N (T4.L 3457027) (T4.L 5422025926436) (T4.L 117194890298591726) (T4.L 0)) (T4.N (T4.L 264288462) (T4.L 83906057594564) (T4.L 1028080582524565920) (T4.L 0)) (T4.N (T4.L 10580747264) (T4.L 1081304348644370) (T4.L 8210411670865707652) (T4.L 0))))) (T4.N (T4.N (T4.N (T4.N (T4.L 2) (T4.L 13841323582) (T4.L 1311524574011392) (T4.L 9622610542448775692)) (T4.N (T4.L 22250) (T4.L 354544947722) (T4.L 14389853899979968) (T4.L 70330430345465913382)) (T4.N (T4.L 5010688) (T4.L 6766787237064) (T4.L 139377036381734912) (T4.L 0)) (T4.N (T4.L 359444904) (T4.L 103079395713070) (T4.L 1213166700730163200) (T4.L 0))) (T4.N (T4.N (T4.L 54) (T4.L 32173819904) (T4.L 2417843507884236) (T4.L 15937437895497941056)) (T4.N (T4.L 101698) (T4.L 759327910200) (T4.L 25664286467296970) (T4.L 0)) (T4.N (T4.L 15757502) (T4.L 13625712407808) (T4.L 241664733752111550) (T4.L 0)) (T4.N (T4.L 938748852) (T4.L 197711788129024) (T4.L 2052770073254433792) (T4.L 0))) (T4.N (T4.N (T4.L 585) (T4.L 73089209120) (T4.L 4418269447841280) (T4.L 26266013389911124610)) (T4.N (T4.L 409174) (T4.L 1598909656578) (T4.L 45431965206770144) (T4.L 0)) (T4.N (T4.L 46828032) (T4.L 27077619952640) (T4.L 416337420505729280) (T4.L 0)) (T4.N (T4.L 2370513986) (T4.L 375210787343946) (T4.L 3454021034668672126) (T4.L 0))) (T4.N (T4.N (T4.L 4097) (T4.L 162560142890) (T4.L 8005917788147074) (T4.L 43080678198507903008)) (T4.N (T4.L 1490528) (T4.L 3313846677248) (T4.L 79850366709300780) (T4.L 0)) (T4.N (T4.L 132535702) (T4.L 53143743957460) (T4.L 712827068077888960) (T4.L 0)) (T4.N (T4.L 5807301632) (T4.L 704890732521792) (T4.L 5780314981475902398) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 5) (T4.L 17129359744) (T4.L 1529528503167446) (T4.L 10921427572733267968)) (T4.N (T4.L 32992) (T4.L 429614917632) (T4.L 16641230942906536) (T4.L 79441670148851154112)) (T4.N (T4.L 6711480) (T4.L 8071084479444) (T4.L 160034561092715412) (T4.L 0)) (T4.N (T4.L 458482688) (T4.L 121431903212544) (T4.L 1384388885639414580) (T4.L 0))) (T4.N (T4.N (T4.L 104) (T4.L 39581557440) (T4.L 2813432400120490) (T4.L 18065977945399587372)) (T4.N (T4.L 145578) (T4.L 916112394270) (T4.L 29623482180174912) (T4.L 0)) (T4.N (T4.L 20792120) (T4.L 16197423654282) (T4.L 277031406528143070) (T4.L 0)) (T4.N (T4.L 1186949056) (T4.L 232282884904960) (T4.L 2339169495422851818) (T4.L 0))) (T4.N (T4.N (T4.L 982) (T4.L 89428647940) (T4.L 5130142551375961) (T4.L 29737849339750236888)) (T4.N (T4.L 570078) (T4.L 1921228932216) (T4.L 52345328808710100) (T4.L 0)) (T4.N (T4.L 61000704) (T4.L 32086058000384) (T4.L 476517655182415360) (T4.L 0)) (T4.N (T4.L 2973772212) (T4.L 439684162112802) (T4.L 3930517799844061184) (T4.L 0))) (T4.N (T4.N (T4.L 6378) (T4.L 197902232212) (T4.L 9276756650635608) (T4.L 48717561261903748022)) (T4.N (T4.L 2032290) (T4.L 3966748730794) (T4.L 91840127431009792) (T4.L 0)) (T4.N (T4.L 170727424) (T4.L 62784376939520) (T4.L 814626990010044184) (T4.L 0)) (T4.N (T4.L 7233519619) (T4.L 823987858076150) (T4.L 6568985709446779998) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 12) (T4.L 21166075136) (T4.L 1782753988462274) (T4.L 12391631457494629928)) (T4.N (T4.L 48446) (T4.L 519999315040) (T4.L 19235606795358220) (T4.L 0)) (T4.N (T4.L 8953856) (T4.L 9618503143424) (T4.L 183678041983751325) (T4.L 0)) (T4.N (T4.L 583473184) (T4.L 142953253093376) (T4.L 1579209567281427499) (T4.L 0))) (T4.N (T4.N (T4.L 192) (T4.L 48626519094) (T4.L 3271961746402048) (T4.L 20472509785204469270)) (T4.N (T4.L 206848) (T4.L 1104119260918) (T4.L 34177674464740864) (T4.L 0)) (T4.N (T4.L 27342421) (T4.L 19238893465516) (T4.L 317447518765789464) (T4.L 0)) (T4.N (T4.L 1497705768) (T4.L 272719944823232) (T4.L 2664600634797244428) (T4.L 0))) (T4.N (T4.N (T4.L 1610) (T4.L 109279176298) (T4.L 5953605902182496) (T4.L 33658554486099838720)) (T4.N (T4.L 789640) (T4.L 2306275150210) (T4.L 60283911416633536) (T4.L 0)) (T4.N (T4.L 79229676) (T4.L 37991717107136) (T4.L 545187241854615562) (T4.L 0)) (T4.N (T4.L 3723675326) (T4.L 514914277284172) (T4.L 4471243846198231222) (T4.L 0))) (T4.N (T4.N (T4.L 9792) (T4.L 240639052286) (T4.L 10743948315198452) (T4.L 55076044155484162048)) (T4.N (T4.L 2757826) (T4.L 4743946406976) (T4.L 105585005382256254) (T4.L 0)) (T4.N (T4.L 219358315) (T4.L 74119976256080) (T4.L 930619504576216576) (T4.L 0)) (T4.N (T4.L 8994926602) (T4.L 962633441984512) (T4.L 7462827980729244054) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 27) (T4.L 26114971540) (T4.L 2076733260276736) (T4.L 14055334298743378466)) (T4.N (T4.L 70488) (T4.L 628709513216) (T4.L 22223875320324628) (T4.L 0)) (T4.N (T4.L 11899934) (T4.L 11452882689344) (T4.L 210728468386953976) (T4.L 0)) (T4.N (T4.L 740890786) (T4.L 168174207315550) (T4.L 1800805246224619946) (T4.L 0))) (T4.N (T4.N (T4.L 340) (T4.L 59656252987) (T4.L 3803171849124234) (T4.L 23192540574062407000)) (T4.N (T4.L 291874) (T4.L 1329347719190) (T4.L 39413984631175424) (T4.L 0)) (T4.N (T4.L 35839008) (T4.L 22833193070488) (T4.L 363616502537591540) (T4.L 0)) (T4.N (T4.L 1886061684) (T4.L 319989057373738) (T4.L 3034260225632153600) (T4.L 0))) (T4.N (T4.N (T4.L 2590) (T4.L 133366383848) (T4.L 6905681325194186) (T4.L 38084899172434148232)) (T4.N (T4.L 1087744) (T4.L 2765837686784) (T4.L 69395901032399360) (T4.L 0)) (T4.N (T4.L 102614114) (T4.L 44950311372460) (T4.L 623515053047830240) (T4.L 0)) (T4.N (T4.L 4654300706) (T4.L 602644050950309) (T4.L 5084659675675275560) (T4.L 0))) (T4.N (T4.N (T4.L 14848) (T4.L 292260340224) (T4.L 12437027325849664) (T4.L 62246512403548480780)) (T4.N (T4.L 3725410) (T4.L 5668311927092) (T4.L 121335513847754770) (T4.L 0)) (T4.N (T4.L 281138048) (T4.L 87439435240798) (T4.L 1062736511703408640) (T4.L 0)) (T4.N (T4.L 11166959338) (T4.L 1123945306048160) (T4.L 8475550903782345984) (T4.L 0))))))

def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2 f d lo && checkPow2 f d (lo + 2 ^ d)

lemma checkPow2_true {f : ℕ → Bool} {d lo : ℕ} (h : checkPow2 f d lo = true) :
    ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true := by
  induction d generalizing lo with
  | zero =>
    intro k h1 h2
    have hk : k = lo := by omega
    subst hk; simpa [checkPow2] using h
  | succ d ih =>
    unfold checkPow2 at h
    rw [Bool.and_eq_true] at h
    intro k h1 h2
    by_cases hlt : k < lo + 2 ^ d
    · exact ih h.1 k h1 hlt
    · exact ih h.2 k (by omega) (by rw [pow_succ] at h2; omega)

def sumPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => sumPow2 f d lo + sumPow2 f d (lo + 2 ^ d)

lemma sumPow2_eq (f : ℕ → ℕ) (d lo : ℕ) :
    sumPow2 f d lo = ∑ k ∈ Finset.Ico lo (lo + 2 ^ d), f k := by
  induction d generalizing lo with
  | zero => simp [sumPow2]
  | succ d ih =>
    unfold sumPow2
    rw [ih lo, ih (lo + 2 ^ d), show lo + 2 ^ (d + 1) = (lo + 2 ^ d) + 2 ^ d by rw [pow_succ]; ring]
    exact Finset.sum_Ico_consecutive f (Nat.le_add_right lo (2 ^ d))
      (Nat.le_add_right (lo + 2 ^ d) (2 ^ d))

def checkQOne (n : ℕ) : Bool :=
  if n ≤ 840 then
    let lhs := qTree.get n + (if rhsNegSet.contains n then 1 else 0) + sumPentsF qTree.get n negPents 0
    let rhs := (if rhsPosSet.contains n then 1 else 0) + sumPentsF qTree.get n posPents 0
    lhs == rhs
  else true

lemma qChk0 : checkPow2 checkQOne 7 0 = true := by decide
lemma qChk1 : checkPow2 checkQOne 7 128 = true := by decide
lemma qChk2 : checkPow2 checkQOne 7 256 = true := by decide
lemma qChk3 : checkPow2 checkQOne 7 384 = true := by decide
lemma qChk4 : checkPow2 checkQOne 7 512 = true := by decide
lemma qChk5 : checkPow2 checkQOne 7 640 = true := by decide
lemma qChk6 : checkPow2 checkQOne 7 768 = true := by decide

lemma checkQOne_all {n : ℕ} (hn : n ≤ 840) : checkQOne n = true := by
  by_cases h0 : n < 128
  · exact checkPow2_true qChk0 n (by omega) (by omega)
  · by_cases h1 : n < 256
    · exact checkPow2_true qChk1 n (by omega) (by omega)
    · by_cases h2 : n < 384
      · exact checkPow2_true qChk2 n (by omega) (by omega)
      · by_cases h3 : n < 512
        · exact checkPow2_true qChk3 n (by omega) (by omega)
        · by_cases h4 : n < 640
          · exact checkPow2_true qChk4 n (by omega) (by omega)
          · by_cases h5 : n < 768
            · exact checkPow2_true qChk5 n (by omega) (by omega)
            · exact checkPow2_true qChk6 n (by omega) (by omega)

lemma sumPentsF_congr {f g : ℕ → ℕ} {n : ℕ} {L : List ℕ}
    (hpos : ∀ p ∈ L, 0 < p) (hfg : ∀ m < n, f m = g m) (acc : ℕ) :
    sumPentsF f n L acc = sumPentsF g n L acc := by
  induction L generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    unfold sumPentsF
    split_ifs with hpn
    · have hp := hpos p List.mem_cons_self
      rw [hfg (n - p) (by omega)]
      exact ih (fun x hx => hpos x (List.mem_cons_of_mem p hx)) _
    · rfl

lemma posPents_pos : ∀ p ∈ posPents, 0 < p := by decide
lemma negPents_pos : ∀ p ∈ negPents, 0 < p := by decide

/-- Certified exact table: `qTree.get n = q n` for ALL `n ≤ 840`! -/
theorem qTree_eq : ∀ n ≤ 840, qTree.get n = q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hchk := checkQOne_all hn
    unfold checkQOne at hchk
    simp only [hn, ↓reduceIte, beq_iff_eq] at hchk
    have hrec := q_pentagonal_rec_nat hn
    have hneg := sumPentsF_congr negPents_pos (fun m hm => ih m hm (by omega)) 0
    have hpos := sumPentsF_congr posPents_pos (fun m hm => ih m hm (by omega)) 0
    rw [hneg, hpos] at hchk
    omega

/- Certified base checks for `super_quadratic_q` and `ratio_bound_q` -/

def eTerm (r : ℕ) : ℕ := if r < 418 then 23 * qTree.get (r + 1) - 24 * qTree.get r else 0

lemma eSum0 : sumPow2 eTerm 7 0 = 42948762 := by decide
lemma eSum1 : sumPow2 eTerm 7 128 = 65236620303 := by decide
lemma eSum2 : sumPow2 eTerm 7 256 = 9279027643270 := by decide
lemma eSum3 : sumPow2 eTerm 6 384 = 7293414140131 := by decide

lemma E_int_eq :
    23 + ∑ r ∈ Finset.range 418, (23 * q (r + 1) - 24 * q r) = 16637721352489 := by
  have htot : ∑ k ∈ Finset.Ico 0 448, eTerm k = 16637721352466 := by
    have h0 : ∑ k ∈ Finset.Ico 0 128, eTerm k = 42948762 := by
      simpa [sumPow2_eq] using eSum0
    have h1 : ∑ k ∈ Finset.Ico 128 256, eTerm k = 65236620303 := by
      simpa [sumPow2_eq] using eSum1
    have h2 : ∑ k ∈ Finset.Ico 256 384, eTerm k = 9279027643270 := by
      simpa [sumPow2_eq] using eSum2
    have h3 : ∑ k ∈ Finset.Ico 384 448, eTerm k = 7293414140131 := by
      simpa [sumPow2_eq] using eSum3
    have ha := Finset.sum_Ico_consecutive eTerm (by omega : 0 ≤ 128) (by omega : 128 ≤ 256)
    have hb := Finset.sum_Ico_consecutive eTerm (by omega : 0 ≤ 256) (by omega : 256 ≤ 384)
    have hc := Finset.sum_Ico_consecutive eTerm (by omega : 0 ≤ 384) (by omega : 384 ≤ 448)
    omega
  have hsub : Finset.range 418 ⊆ Finset.Ico 0 448 := by
    intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
  have hsum_eq : ∑ r ∈ Finset.range 418, (23 * q (r + 1) - 24 * q r) = ∑ k ∈ Finset.Ico 0 448, eTerm k := by
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      simp only [eTerm, hr, ↓reduceIte, qTree_eq (r + 1) (by omega), qTree_eq r (by omega)]
    · intro r _ hr
      rw [Finset.mem_range] at hr
      simp only [eTerm, hr, ↓reduceIte]
  omega

def checkRatioOne (k : ℕ) : Bool :=
  if k ≤ 667 then decide (23 * qTree.get (k + 1) ≤ 24 * qTree.get k) else true

lemma ratioChk0 : checkPow2 checkRatioOne 8 418 = true := by decide

lemma ratio_base : ∀ k, 418 ≤ k → k ≤ 667 → 23 * q (k + 1) ≤ 24 * q k := by
  intro k h1 h2
  have h := checkPow2_true ratioChk0 k h1 (by omega)
  unfold checkRatioOne at h
  simp only [h2, ↓reduceIte, decide_eq_true_eq] at h
  rwa [qTree_eq (k + 1) (by omega), qTree_eq k (by omega)] at h

def checkSuperQuadOne (k : ℕ) : Bool :=
  if k ≤ 840 then decide ((k + 1) ^ 2 * 16637721352489 ≤ 24 * qTree.get k) else true

lemma superQuadChk0 : checkPow2 checkSuperQuadOne 8 667 = true := by decide

lemma super_quad_base : ∀ k, 667 ≤ k → k ≤ 840 → (k + 1) ^ 2 * 16637721352489 ≤ 24 * q k := by
  intro k h1 h2
  have h := checkPow2_true superQuadChk0 k h1 (by omega)
  unfold checkSuperQuadOne at h
  simp only [h2, ↓reduceIte, decide_eq_true_eq] at h
  rwa [qTree_eq k h2] at h

/-- Complete unconditional proof for ALL `n ≥ 463`! -/
theorem main_ge_463_final {n : ℕ} (hn : 463 ≤ n) : distinctCount 3 n ≤ oddCount 3 n := by
  have hE : ∀ m, 667 ≤ m →
      (m + 1) ^ 2 * (23 + ∑ r ∈ Finset.range 418, (23 * q (r + 1) - 24 * q r)) ≤ 24 * q m := by
    rw [E_int_eq]
    exact super_quadratic_q super_quad_base
  exact main_ge_463 (ratio_bound_q hE ratio_base) hn

/- ============================================================================
   Section 5: Certified `qa12Tree` (0..462) and Proof for `60 ≤ n ≤ 462`
   ============================================================================ -/

inductive PTree where
  | E : PTree
  | L : ℕ → ℕ → PTree
  | N : PTree → PTree → PTree

def PTree.conv (t : T4) (n : ℕ) : PTree → ℕ
  | PTree.E => 0
  | PTree.L k c => if k ≤ n then c * t.get (n - k) else 0
  | PTree.N l r => l.conv t n + r.conv t n

def PTree.toList : PTree → List (ℕ × ℕ)
  | PTree.E => []
  | PTree.L k c => [(k, c)]
  | PTree.N l r => l.toList ++ r.toList

lemma PTree.conv_eq_evalHist (t : T4) (n : ℕ) (p : PTree) :
    p.conv t n = evalHist (fun k => if k ≤ n then t.get (n - k) else 0) p.toList := by
  induction p with
  | E => rfl
  | L k c =>
    simp only [PTree.conv, PTree.toList, evalHist, add_zero]
    split_ifs <;> ring
  | N l r ihl ihr =>
    simp only [PTree.conv, PTree.toList, evalHist_append, ihl, ihr]

def A12List : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18]
def A12 : Finset ℕ := A12List.toFinset

lemma A12List_nodup : A12List.Nodup := by decide
lemma A12_pos : ∀ a ∈ A12, 0 < a := by decide

def isBad12 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : Bool :=
  (b0 && b1 && b2 && b5) || (b0 && b1 && b3 && b6) || (b0 && b1 && b4 && b8) || (b0 && b1 && b5 && b9) || (b0 && b1 && b7 && b11) || (b0 && b2 && b3 && b9) || (b0 && b2 && b4 && b10) || (b0 && b2 && b5 && b11) || (b1 && b2 && b3 && b5) || (b1 && b2 && b5 && b7) || (b1 && b2 && b6 && b9) || (b1 && b2 && b8 && b10) || (b1 && b2 && b9 && b11) || (b1 && b3 && b4 && b8) || (b1 && b3 && b5 && b9) || (b1 && b3 && b7 && b11) || (b1 && b4 && b5 && b10) || (b2 && b3 && b5 && b6) || (b2 && b3 && b7 && b9) || (b2 && b4 && b5 && b8) || (b2 && b4 && b7 && b10) || (b2 && b5 && b7 && b11) || (b3 && b4 && b6 && b8) || (b3 && b4 && b9 && b10) || (b3 && b5 && b6 && b9) || (b3 && b5 && b8 && b10) || (b3 && b5 && b9 && b11) || (b3 && b6 && b7 && b11) || (b4 && b5 && b8 && b9) || (b4 && b5 && b10 && b11) || (b4 && b7 && b8 && b11) || (b5 && b6 && b7 && b9) || (b5 && b7 && b8 && b10) || (b5 && b7 && b9 && b11) || (b6 && b8 && b9 && b10) || (b8 && b9 && b10 && b11)

def isBad12F (S : Finset ℕ) : Bool :=
  isBad12 (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S)) (decide (4 ∈ S))
    (decide (5 ∈ S)) (decide (6 ∈ S)) (decide (8 ∈ S)) (decide (9 ∈ S))
    (decide (10 ∈ S)) (decide (12 ∈ S)) (decide (15 ∈ S)) (decide (18 ∈ S))

def isBad12L (l : List ℕ) : Bool :=
  isBad12 (l.contains 1) (l.contains 2) (l.contains 3) (l.contains 4)
    (l.contains 5) (l.contains 6) (l.contains 8) (l.contains 9)
    (l.contains 10) (l.contains 12) (l.contains 15) (l.contains 18)

lemma isBad12L_eq (l : List ℕ) : isBad12L l = isBad12F l.toFinset := by
  unfold isBad12L isBad12F
  simp only [List.contains_eq_mem, List.mem_toFinset]

lemma hasForb4_of_isBad12F {S : Finset ℕ} (h : isBad12F S = true) : HasForb4 S := by
  unfold isBad12F isBad12 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  repeat' rcases h with h | h
  · exact ⟨1, h.1.1.1, 2, h.1.1.2, 3, h.1.2, 6, h.2, by decide⟩
  · exact ⟨1, h.1.1.1, 2, h.1.1.2, 4, h.1.2, 8, h.2, by decide⟩
  · exact ⟨1, h.1.1.1, 2, h.1.1.2, 5, h.1.2, 10, h.2, by decide⟩
  · exact ⟨1, h.1.1.1, 2, h.1.1.2, 6, h.1.2, 12, h.2, by decide⟩
  · exact ⟨1, h.1.1.1, 2, h.1.1.2, 9, h.1.2, 18, h.2, by decide⟩
  · exact ⟨1, h.1.1.1, 3, h.1.1.2, 4, h.1.2, 12, h.2, by decide⟩
  · exact ⟨1, h.1.1.1, 3, h.1.1.2, 5, h.1.2, 15, h.2, by decide⟩
  · exact ⟨1, h.1.1.1, 3, h.1.1.2, 6, h.1.2, 18, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 3, h.1.1.2, 4, h.1.2, 6, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 3, h.1.1.2, 6, h.1.2, 9, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 3, h.1.1.2, 8, h.1.2, 12, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 3, h.1.1.2, 10, h.1.2, 15, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 3, h.1.1.2, 12, h.1.2, 18, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 4, h.1.1.2, 5, h.1.2, 10, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 4, h.1.1.2, 6, h.1.2, 12, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 4, h.1.1.2, 9, h.1.2, 18, h.2, by decide⟩
  · exact ⟨2, h.1.1.1, 5, h.1.1.2, 6, h.1.2, 15, h.2, by decide⟩
  · exact ⟨3, h.1.1.1, 4, h.1.1.2, 6, h.1.2, 8, h.2, by decide⟩
  · exact ⟨3, h.1.1.1, 4, h.1.1.2, 9, h.1.2, 12, h.2, by decide⟩
  · exact ⟨3, h.1.1.1, 5, h.1.1.2, 6, h.1.2, 10, h.2, by decide⟩
  · exact ⟨3, h.1.1.1, 5, h.1.1.2, 9, h.1.2, 15, h.2, by decide⟩
  · exact ⟨3, h.1.1.1, 6, h.1.1.2, 9, h.1.2, 18, h.2, by decide⟩
  · exact ⟨4, h.1.1.1, 5, h.1.1.2, 8, h.1.2, 10, h.2, by decide⟩
  · exact ⟨4, h.1.1.1, 5, h.1.1.2, 12, h.1.2, 15, h.2, by decide⟩
  · exact ⟨4, h.1.1.1, 6, h.1.1.2, 8, h.1.2, 12, h.2, by decide⟩
  · exact ⟨4, h.1.1.1, 6, h.1.1.2, 10, h.1.2, 15, h.2, by decide⟩
  · exact ⟨4, h.1.1.1, 6, h.1.1.2, 12, h.1.2, 18, h.2, by decide⟩
  · exact ⟨4, h.1.1.1, 8, h.1.1.2, 9, h.1.2, 18, h.2, by decide⟩
  · exact ⟨5, h.1.1.1, 6, h.1.1.2, 10, h.1.2, 12, h.2, by decide⟩
  · exact ⟨5, h.1.1.1, 6, h.1.1.2, 15, h.1.2, 18, h.2, by decide⟩
  · exact ⟨5, h.1.1.1, 9, h.1.1.2, 10, h.1.2, 18, h.2, by decide⟩
  · exact ⟨6, h.1.1.1, 8, h.1.1.2, 9, h.1.2, 12, h.2, by decide⟩
  · exact ⟨6, h.1.1.1, 9, h.1.1.2, 10, h.1.2, 15, h.2, by decide⟩
  · exact ⟨6, h.1.1.1, 9, h.1.1.2, 12, h.1.2, 18, h.2, by decide⟩
  · exact ⟨8, h.1.1.1, 10, h.1.1.2, 12, h.1.2, 15, h.2, by decide⟩
  · exact ⟨10, h.1.1.1, 12, h.1.1.2, 15, h.1.2, 18, h.2, by decide⟩

def qa12Tree : T4 := (T4.N (T4.N (T4.N (T4.N (T4.N (T4.L 1) (T4.L 23344339) (T4.L 0) (T4.L 0)) (T4.N (T4.L 115) (T4.L 510651112) (T4.L 0) (T4.L 0)) (T4.N (T4.L 14452) (T4.L 8620954280) (T4.L 0) (T4.L 0)) (T4.N (T4.L 751662) (T4.L 118930323455) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 1) (T4.L 51943417) (T4.L 0) (T4.L 0)) (T4.N (T4.L 434) (T4.L 1057737822) (T4.L 0) (T4.L 0)) (T4.N (T4.L 41318) (T4.L 16902497518) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1846829) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 5) (T4.L 113299404) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1497) (T4.L 2158289548) (T4.L 0) (T4.L 0)) (T4.N (T4.L 112894) (T4.L 32748931122) (T4.L 0) (T4.L 0)) (T4.N (T4.L 4410907) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 27) (T4.L 242608515) (T4.L 0) (T4.L 0)) (T4.N (T4.L 4797) (T4.L 4342264028) (T4.L 0) (T4.L 0)) (T4.N (T4.L 296465) (T4.L 62742597488) (T4.L 0) (T4.L 0)) (T4.N (T4.L 10267341) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 28567204) (T4.L 0) (T4.L 0)) (T4.N (T4.L 161) (T4.L 613511233) (T4.L 0) (T4.L 0)) (T4.N (T4.L 18880) (T4.L 10212982585) (T4.L 0) (T4.L 0)) (T4.N (T4.L 943727) (T4.L 139324566475) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 2) (T4.L 63239697) (T4.L 0) (T4.L 0)) (T4.N (T4.L 596) (T4.L 1265919720) (T4.L 0) (T4.L 0)) (T4.N (T4.L 53335) (T4.L 19963389844) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2301749) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 8) (T4.L 137285915) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2016) (T4.L 2573777323) (T4.L 0) (T4.L 0)) (T4.N (T4.L 144220) (T4.L 38568796892) (T4.L 0) (T4.L 0)) (T4.N (T4.L 5460943) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 38) (T4.L 292677702) (T4.L 0) (T4.L 0)) (T4.N (T4.L 6354) (T4.L 5160639332) (T4.L 0) (T4.L 0)) (T4.N (T4.L 375274) (T4.L 73692016776) (T4.L 0) (T4.L 0)) (T4.N (T4.L 12634590) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 34912457) (T4.L 0) (T4.L 0)) (T4.N (T4.L 225) (T4.L 736364629) (T4.L 0) (T4.L 0)) (T4.N (T4.L 24586) (T4.L 12089672006) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1182607) (T4.L 163113767207) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 3) (T4.L 76898712) (T4.L 0) (T4.L 0)) (T4.N (T4.L 813) (T4.L 1513677423) (T4.L 0) (T4.L 0)) (T4.N (T4.L 68659) (T4.L 23561358314) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2863784) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 13) (T4.L 166162361) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2702) (T4.L 3066587787) (T4.L 0) (T4.L 0)) (T4.N (T4.L 183799) (T4.L 45391451435) (T4.L 0) (T4.L 0)) (T4.N (T4.L 6750340) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 56) (T4.L 352708041) (T4.L 0) (T4.L 0)) (T4.N (T4.L 8386) (T4.L 6128239513) (T4.L 0) (T4.L 0)) (T4.N (T4.L 474021) (T4.L 86495281704) (T4.L 0) (T4.L 0)) (T4.N (T4.L 15525326) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 42611907) (T4.L 0) (T4.L 0)) (T4.N (T4.L 314) (T4.L 882962966) (T4.L 0) (T4.L 0)) (T4.N (T4.L 31919) (T4.L 14300320452) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1479202) (T4.L 190846687442) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 3) (T4.L 93396034) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1106) (T4.L 1808280562) (T4.L 0) (T4.L 0)) (T4.N (T4.L 88154) (T4.L 27787739823) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3557059) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 19) (T4.L 200889156) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3607) (T4.L 3650636986) (T4.L 0) (T4.L 0)) (T4.N (T4.L 233695) (T4.L 53384470577) (T4.L 0) (T4.L 0)) (T4.N (T4.L 8331390) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 82) (T4.L 424610796) (T4.L 0) (T4.L 0)) (T4.N (T4.L 11027) (T4.L 7271399591) (T4.L 0) (T4.L 0)) (T4.N (T4.L 597513) (T4.L 101456990563) (T4.L 0) (T4.L 0)) (T4.N (T4.L 19050661) (T4.L 0) (T4.L 0) (T4.L 0))))) (T4.N (T4.N (T4.N (T4.N (T4.L 0) (T4.L 24555993) (T4.L 0) (T4.L 0)) (T4.N (T4.L 124) (T4.L 534674343) (T4.L 0) (T4.L 0)) (T4.N (T4.L 15457) (T4.L 8994693077) (T4.L 0) (T4.L 0)) (T4.N (T4.L 795805) (T4.L 123737709840) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 1) (T4.L 54568949) (T4.L 0) (T4.L 0)) (T4.N (T4.L 470) (T4.L 1106427608) (T4.L 0) (T4.L 0)) (T4.N (T4.L 44053) (T4.L 17621858976) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1951666) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 6) (T4.L 118884105) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1614) (T4.L 2255592618) (T4.L 0) (T4.L 0)) (T4.N (T4.L 120049) (T4.L 34118136538) (T4.L 0) (T4.L 0)) (T4.N (T4.L 4653479) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 29) (T4.L 254284741) (T4.L 0) (T4.L 0)) (T4.N (T4.L 5149) (T4.L 4534157678) (T4.L 0) (T4.L 0)) (T4.N (T4.L 314526) (T4.L 65321175023) (T4.L 0) (T4.L 0)) (T4.N (T4.L 10815408) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 30039954) (T4.L 0) (T4.L 0)) (T4.N (T4.L 175) (T4.L 642214265) (T4.L 0) (T4.L 0)) (T4.N (T4.L 20175) (T4.L 10653672105) (T4.L 0) (T4.L 0)) (T4.N (T4.L 998668) (T4.L 144933512653) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 2) (T4.L 66415794) (T4.L 0) (T4.L 0)) (T4.N (T4.L 644) (T4.L 1323885113) (T4.L 0) (T4.L 0)) (T4.N (T4.L 56826) (T4.L 20809199970) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2431353) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 10) (T4.L 144011903) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2170) (T4.L 2689225272) (T4.L 0) (T4.L 0)) (T4.N (T4.L 153269) (T4.L 40174330735) (T4.L 0) (T4.L 0)) (T4.N (T4.L 5758976) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 43) (T4.L 306682283) (T4.L 0) (T4.L 0)) (T4.N (T4.L 6814) (T4.L 5387591358) (T4.L 0) (T4.L 0)) (T4.N (T4.L 397920) (T4.L 76707902193) (T4.L 0) (T4.L 0)) (T4.N (T4.L 13304206) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 36700358) (T4.L 0) (T4.L 0)) (T4.N (T4.L 246) (T4.L 770627483) (T4.L 0) (T4.L 0)) (T4.N (T4.L 26251) (T4.L 12608927674) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1250871) (T4.L 169654039193) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 2) (T4.L 80736470) (T4.L 0) (T4.L 0)) (T4.N (T4.L 879) (T4.L 1582625710) (T4.L 0) (T4.L 0)) (T4.N (T4.L 73105) (T4.L 24555158502) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3023748) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 14) (T4.L 174254318) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2906) (T4.L 3203452534) (T4.L 0) (T4.L 0)) (T4.N (T4.L 195214) (T4.L 47272872408) (T4.L 0) (T4.L 0)) (T4.N (T4.L 7115991) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 63) (T4.L 369488701) (T4.L 0) (T4.L 0)) (T4.N (T4.L 8983) (T4.L 6396448545) (T4.L 0) (T4.L 0)) (T4.N (T4.L 502363) (T4.L 90020443150) (T4.L 0) (T4.L 0)) (T4.N (T4.L 16342362) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 1) (T4.L 44779792) (T4.L 0) (T4.L 0)) (T4.N (T4.L 341) (T4.L 923825466) (T4.L 0) (T4.L 0)) (T4.N (T4.L 34056) (T4.L 14911709953) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1563868) (T4.L 198468454800) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 3) (T4.L 98028128) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1195) (T4.L 1890222726) (T4.L 0) (T4.L 0)) (T4.N (T4.L 93799) (T4.L 28954629275) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3754192) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 19) (T4.L 210614374) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3876) (T4.L 3812761266) (T4.L 0) (T4.L 0)) (T4.N (T4.L 248067) (T4.L 55587760910) (T4.L 0) (T4.L 0)) (T4.N (T4.L 8779367) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 88) (T4.L 444698358) (T4.L 0) (T4.L 0)) (T4.N (T4.L 11803) (T4.L 7588125265) (T4.L 0) (T4.L 0)) (T4.N (T4.L 632918) (T4.L 105574892444) (T4.L 0) (T4.L 0)) (T4.N (T4.L 20046263) (T4.L 0) (T4.L 0) (T4.L 0))))) (T4.N (T4.N (T4.N (T4.N (T4.L 0) (T4.L 25828376) (T4.L 0) (T4.L 0)) (T4.N (T4.L 136) (T4.L 559792820) (T4.L 0) (T4.L 0)) (T4.N (T4.L 16526) (T4.L 9384176686) (T4.L 0) (T4.L 0)) (T4.N (T4.L 842440) (T4.L 128734330977) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 1) (T4.L 57322749) (T4.L 0) (T4.L 0)) (T4.N (T4.L 508) (T4.L 1157291108) (T4.L 0) (T4.L 0)) (T4.N (T4.L 46961) (T4.L 18370988474) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2062230) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 7) (T4.L 124735137) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1738) (T4.L 2357153163) (T4.L 0) (T4.L 0)) (T4.N (T4.L 127639) (T4.L 35543032544) (T4.L 0) (T4.L 0)) (T4.N (T4.L 4908897) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 33) (T4.L 266505133) (T4.L 0) (T4.L 0)) (T4.N (T4.L 5524) (T4.L 4734286911) (T4.L 0) (T4.L 0)) (T4.N (T4.L 333641) (T4.L 68002900978) (T4.L 0) (T4.L 0)) (T4.N (T4.L 11391693) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 31586029) (T4.L 0) (T4.L 0)) (T4.N (T4.L 192) (T4.L 672218951) (T4.L 0) (T4.L 0)) (T4.N (T4.L 21553) (T4.L 11112842978) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1056686) (T4.L 150762376924) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 1) (T4.L 69746112) (T4.L 0) (T4.L 0)) (T4.N (T4.L 697) (T4.L 1384425139) (T4.L 0) (T4.L 0)) (T4.N (T4.L 60535) (T4.L 21689858074) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2567979) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 10) (T4.L 151056780) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2335) (T4.L 2809699881) (T4.L 0) (T4.L 0)) (T4.N (T4.L 162860) (T4.L 41844892785) (T4.L 0) (T4.L 0)) (T4.N (T4.L 6072684) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 48) (T4.L 321335890) (T4.L 0) (T4.L 0)) (T4.N (T4.L 7303) (T4.L 5624237839) (T4.L 0) (T4.L 0)) (T4.N (T4.L 421878) (T4.L 79843938717) (T4.L 0) (T4.L 0)) (T4.N (T4.L 14008062) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 38576713) (T4.L 0) (T4.L 0)) (T4.N (T4.L 267) (T4.L 806435951) (T4.L 0) (T4.L 0)) (T4.N (T4.L 28024) (T4.L 13149861917) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1322921) (T4.L 176449744487) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 2) (T4.L 84759452) (T4.L 0) (T4.L 0)) (T4.N (T4.L 951) (T4.L 1654620971) (T4.L 0) (T4.L 0)) (T4.N (T4.L 77824) (T4.L 25589727110) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3192315) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 14) (T4.L 182727698) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3125) (T4.L 3346247616) (T4.L 0) (T4.L 0)) (T4.N (T4.L 207310) (T4.L 49230177868) (T4.L 0) (T4.L 0)) (T4.N (T4.L 7500736) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 67) (T4.L 387042773) (T4.L 0) (T4.L 0)) (T4.N (T4.L 9621) (T4.L 6676061058) (T4.L 0) (T4.L 0)) (T4.N (T4.L 532333) (T4.L 93685478541) (T4.L 0) (T4.L 0)) (T4.N (T4.L 17200887) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 1) (T4.L 47054259) (T4.L 0) (T4.L 0)) (T4.N (T4.L 369) (T4.L 966521668) (T4.L 0) (T4.L 0)) (T4.N (T4.L 36330) (T4.L 15548511268) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1653194) (T4.L 206386741449) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 5) (T4.L 102882429) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1288) (T4.L 1975768040) (T4.L 0) (T4.L 0)) (T4.N (T4.L 99791) (T4.L 30169182779) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3961847) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 22) (T4.L 220795398) (T4.L 0) (T4.L 0)) (T4.N (T4.L 4163) (T4.L 3981876714) (T4.L 0) (T4.L 0)) (T4.N (T4.L 263289) (T4.L 57879550257) (T4.L 0) (T4.L 0)) (T4.N (T4.L 9250564) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 96) (T4.L 465706711) (T4.L 0) (T4.L 0)) (T4.N (T4.L 12631) (T4.L 7918255085) (T4.L 0) (T4.L 0)) (T4.N (T4.L 670336) (T4.L 109855534108) (T4.L 0) (T4.L 0)) (T4.N (T4.L 21092092) (T4.L 0) (T4.L 0) (T4.L 0))))) (T4.N (T4.N (T4.N (T4.N (T4.L 0) (T4.L 27164420) (T4.L 0) (T4.L 0)) (T4.N (T4.L 149) (T4.L 586054954) (T4.L 0) (T4.L 0)) (T4.N (T4.L 17665) (T4.L 9790049772) (T4.L 0) (T4.L 0)) (T4.N (T4.L 891701) (T4.L 133927441339) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 1) (T4.L 60210888) (T4.L 0) (T4.L 0)) (T4.N (T4.L 551) (T4.L 1210422457) (T4.L 0) (T4.L 0)) (T4.N (T4.L 50051) (T4.L 19151083829) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2178818) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 7) (T4.L 130864800) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1872) (T4.L 2463151965) (T4.L 0) (T4.L 0)) (T4.N (T4.L 135686) (T4.L 37025823070) (T4.L 0) (T4.L 0)) (T4.N (T4.L 5177822) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 36) (T4.L 279294238) (T4.L 0) (T4.L 0)) (T4.N (T4.L 5925) (T4.L 4942995053) (T4.L 0) (T4.L 0)) (T4.N (T4.L 353868) (T4.L 70791791976) (T4.L 0) (T4.L 0)) (T4.N (T4.L 11997600) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 1) (T4.L 33208967) (T4.L 0) (T4.L 0)) (T4.N (T4.L 208) (T4.L 703582523) (T4.L 0) (T4.L 0)) (T4.N (T4.L 23022) (T4.L 11591248524) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1117939) (T4.L 156819558052) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 2) (T4.L 73237901) (T4.L 0) (T4.L 0)) (T4.N (T4.L 754) (T4.L 1447650706) (T4.L 0) (T4.L 0)) (T4.N (T4.L 64474) (T4.L 22606760579) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2711994) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 10) (T4.L 158435171) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2513) (T4.L 2935413647) (T4.L 0) (T4.L 0)) (T4.N (T4.L 173025) (T4.L 43583045974) (T4.L 0) (T4.L 0)) (T4.N (T4.L 6402864) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 51) (T4.L 336667672) (T4.L 0) (T4.L 0)) (T4.N (T4.L 7827) (T4.L 5870981072) (T4.L 0) (T4.L 0)) (T4.N (T4.L 447219) (T4.L 83104786464) (T4.L 0) (T4.L 0)) (T4.N (T4.L 14747846) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 1) (T4.L 40545759) (T4.L 0) (T4.L 0)) (T4.N (T4.L 288) (T4.L 843857615) (T4.L 0) (T4.L 0)) (T4.N (T4.L 29911) (T4.L 13713354638) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1398959) (T4.L 183510601193) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 4) (T4.L 88976292) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1025) (T4.L 1729793883) (T4.L 0) (T4.L 0)) (T4.N (T4.L 82834) (T4.L 26666690933) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3369931) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 17) (T4.L 191599918) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3358) (T4.L 3495222543) (T4.L 0) (T4.L 0)) (T4.N (T4.L 220123) (T4.L 51266346413) (T4.L 0) (T4.L 0)) (T4.N (T4.L 7905533) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 73) (T4.L 405404802) (T4.L 0) (T4.L 0)) (T4.N (T4.L 10302) (T4.L 6967548068) (T4.L 0) (T4.L 0)) (T4.N (T4.L 564017) (T4.L 97495791909) (T4.L 0) (T4.L 0)) (T4.N (T4.L 18102944) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 49440368) (T4.L 0) (T4.L 0)) (T4.N (T4.L 400) (T4.L 1011131394) (T4.L 0) (T4.L 0)) (T4.N (T4.L 38747) (T4.L 16211751368) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1747430) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 5) (T4.L 107969261) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1388) (T4.L 2065070279) (T4.L 0) (T4.L 0)) (T4.N (T4.L 106149) (T4.L 31433294295) (T4.L 0) (T4.L 0)) (T4.N (T4.L 4180563) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 25) (T4.L 231452919) (T4.L 0) (T4.L 0)) (T4.N (T4.L 4469) (T4.L 4158276063) (T4.L 0) (T4.L 0)) (T4.N (T4.L 279404) (T4.L 60263298582) (T4.L 0) (T4.L 0)) (T4.N (T4.L 9746150) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 105) (T4.L 487676737) (T4.L 0) (T4.L 0)) (T4.N (T4.L 13512) (T4.L 8262340321) (T4.L 0) (T4.L 0)) (T4.N (T4.L 709879) (T4.L 114305178579) (T4.L 0) (T4.L 0)) (T4.N (T4.L 22190602) (T4.L 0) (T4.L 0) (T4.L 0))))))
def c12Tree : PTree := (PTree.N (PTree.N (PTree.N (PTree.N (PTree.N (PTree.N (PTree.L 0 1) (PTree.L 1 1)) (PTree.N (PTree.L 2 1) (PTree.N (PTree.L 3 2) (PTree.L 4 2)))) (PTree.N (PTree.N (PTree.L 5 3) (PTree.N (PTree.L 6 4) (PTree.L 7 4))) (PTree.N (PTree.L 8 5) (PTree.N (PTree.L 9 7) (PTree.L 10 8))))) (PTree.N (PTree.N (PTree.N (PTree.L 11 9) (PTree.N (PTree.L 12 11) (PTree.L 13 12))) (PTree.N (PTree.L 14 14) (PTree.N (PTree.L 15 18) (PTree.L 16 18)))) (PTree.N (PTree.N (PTree.L 17 20) (PTree.N (PTree.L 18 25) (PTree.L 19 26))) (PTree.N (PTree.L 20 29) (PTree.N (PTree.L 21 33) (PTree.L 22 34)))))) (PTree.N (PTree.N (PTree.N (PTree.N (PTree.L 23 38) (PTree.N (PTree.L 24 43) (PTree.L 25 44))) (PTree.N (PTree.L 26 47) (PTree.N (PTree.L 27 53) (PTree.L 28 55)))) (PTree.N (PTree.N (PTree.L 29 58) (PTree.N (PTree.L 30 64) (PTree.L 31 64))) (PTree.N (PTree.L 32 68) (PTree.N (PTree.L 33 75) (PTree.L 34 74))))) (PTree.N (PTree.N (PTree.N (PTree.L 35 77) (PTree.N (PTree.L 36 83) (PTree.L 37 83))) (PTree.N (PTree.L 38 86) (PTree.N (PTree.L 39 90) (PTree.L 40 89)))) (PTree.N (PTree.N (PTree.L 41 91) (PTree.N (PTree.L 42 96) (PTree.L 43 94))) (PTree.N (PTree.L 44 94) (PTree.N (PTree.L 45 99) (PTree.L 46 96))))))) (PTree.N (PTree.N (PTree.N (PTree.N (PTree.N (PTree.L 47 96) (PTree.L 48 99)) (PTree.N (PTree.L 49 94) (PTree.N (PTree.L 50 94) (PTree.L 51 96)))) (PTree.N (PTree.N (PTree.L 52 91) (PTree.N (PTree.L 53 89) (PTree.L 54 90))) (PTree.N (PTree.L 55 86) (PTree.N (PTree.L 56 83) (PTree.L 57 83))))) (PTree.N (PTree.N (PTree.N (PTree.L 58 77) (PTree.N (PTree.L 59 74) (PTree.L 60 75))) (PTree.N (PTree.L 61 68) (PTree.N (PTree.L 62 64) (PTree.L 63 64)))) (PTree.N (PTree.N (PTree.L 64 58) (PTree.N (PTree.L 65 55) (PTree.L 66 53))) (PTree.N (PTree.L 67 47) (PTree.N (PTree.L 68 44) (PTree.L 69 43)))))) (PTree.N (PTree.N (PTree.N (PTree.N (PTree.L 70 38) (PTree.N (PTree.L 71 34) (PTree.L 72 33))) (PTree.N (PTree.L 73 29) (PTree.N (PTree.L 74 26) (PTree.L 75 25)))) (PTree.N (PTree.N (PTree.L 76 20) (PTree.N (PTree.L 77 18) (PTree.L 78 18))) (PTree.N (PTree.L 79 14) (PTree.N (PTree.L 80 12) (PTree.L 81 11))))) (PTree.N (PTree.N (PTree.N (PTree.L 82 9) (PTree.N (PTree.L 83 8) (PTree.L 84 7))) (PTree.N (PTree.L 85 5) (PTree.N (PTree.L 86 4) (PTree.L 87 4)))) (PTree.N (PTree.N (PTree.L 88 3) (PTree.N (PTree.L 89 2) (PTree.L 90 2))) (PTree.N (PTree.L 91 1) (PTree.N (PTree.L 92 1) (PTree.L 93 1))))))))
def gAll12Tree : PTree := (PTree.N (PTree.N (PTree.N (PTree.N (PTree.N (PTree.N (PTree.L 0 1) (PTree.L 1 1)) (PTree.N (PTree.L 2 1) (PTree.L 3 2))) (PTree.N (PTree.N (PTree.L 4 2) (PTree.L 5 3)) (PTree.N (PTree.L 6 4) (PTree.L 7 4)))) (PTree.N (PTree.N (PTree.N (PTree.L 8 5) (PTree.L 9 7)) (PTree.N (PTree.L 10 8) (PTree.L 11 9))) (PTree.N (PTree.N (PTree.L 12 10) (PTree.L 13 12)) (PTree.N (PTree.L 14 14) (PTree.N (PTree.L 15 16) (PTree.L 16 17)))))) (PTree.N (PTree.N (PTree.N (PTree.N (PTree.L 17 19) (PTree.L 18 23)) (PTree.N (PTree.L 19 26) (PTree.L 20 24))) (PTree.N (PTree.N (PTree.L 21 26) (PTree.L 22 30)) (PTree.N (PTree.L 23 36) (PTree.N (PTree.L 24 34) (PTree.L 25 34))))) (PTree.N (PTree.N (PTree.N (PTree.L 26 37) (PTree.L 27 43)) (PTree.N (PTree.L 28 43) (PTree.L 29 45))) (PTree.N (PTree.N (PTree.L 30 39) (PTree.L 31 48)) (PTree.N (PTree.L 32 51) (PTree.N (PTree.L 33 47) (PTree.L 34 48))))))) (PTree.N (PTree.N (PTree.N (PTree.N (PTree.N (PTree.L 35 46) (PTree.L 36 43)) (PTree.N (PTree.L 37 54) (PTree.L 38 45))) (PTree.N (PTree.N (PTree.L 39 44) (PTree.L 40 44)) (PTree.N (PTree.L 41 47) (PTree.L 42 43)))) (PTree.N (PTree.N (PTree.N (PTree.L 43 40) (PTree.L 44 37)) (PTree.N (PTree.L 45 32) (PTree.L 46 30))) (PTree.N (PTree.N (PTree.L 47 37) (PTree.L 48 29)) (PTree.N (PTree.L 49 30) (PTree.N (PTree.L 50 25) (PTree.L 51 21)))))) (PTree.N (PTree.N (PTree.N (PTree.N (PTree.L 52 25) (PTree.L 53 19)) (PTree.N (PTree.L 54 12) (PTree.L 55 13))) (PTree.N (PTree.N (PTree.L 56 12) (PTree.L 57 12)) (PTree.N (PTree.L 58 9) (PTree.N (PTree.L 59 10) (PTree.L 60 9))))) (PTree.N (PTree.N (PTree.N (PTree.L 61 6) (PTree.L 62 3)) (PTree.N (PTree.L 63 2) (PTree.L 64 2))) (PTree.N (PTree.N (PTree.L 65 1) (PTree.L 66 1)) (PTree.N (PTree.L 67 1) (PTree.N (PTree.L 68 1) (PTree.L 69 1))))))))
def gBad4Tree : T4 := (T4.N (T4.N (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 1) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 2) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)))) (T4.N (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 3) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 1) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0))) (T4.N (T4.N (T4.L 2) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)) (T4.N (T4.L 0) (T4.L 0) (T4.L 0) (T4.L 0)))))

lemma chk_c12 : histOfList (fun _ => true) A12List [] 0 = c12Tree.toList := by decide
lemma chk_gall12 : histOfList (fun l => !isBad12L l) A12List [] 0 = gAll12Tree.toList := by decide

def gBad4List : List (ℕ × ℕ) := [(12, 1), (15, 2), (18, 1), (20, 2), (21, 3), (24, 3), (25, 1), (27, 1), (28, 3), (30, 3), (32, 1), (33, 2), (35, 3), (36, 2), (39, 1), (40, 2), (42, 1), (44, 1), (45, 2), (55, 1)]
lemma chk_gbad4 : histOfList (fun l => isBad12L l && (l.length == 4)) A12List [] 0 = gBad4List := by decide

def gBad4Lookup (n : ℕ) : ℕ := evalHist (fun k => if k == n then 1 else 0) gBad4List

def checkGBad4Tree (n : ℕ) : Bool :=
  if n ≤ 93 then gBad4Tree.get n == gBad4Lookup n else true

lemma chk_gbad4_tree : checkPow2 checkGBad4Tree 7 0 = true := by decide

lemma gBad4List_le_93 : ∀ p ∈ gBad4List, p.1 ≤ 93 := by decide

lemma gBad4Tree_eq (n : ℕ) :
    (A12.powerset.filter (fun S => isBad12F S = true ∧ S.card = 4 ∧ S.sum id = n)).card =
      if n ≤ 93 then gBad4Tree.get n else 0 := by
  have hev : (A12.powerset.filter (fun S => isBad12F S = true ∧ S.card = 4 ∧ S.sum id = n)).card =
      gBad4Lookup n := by
    unfold A12 gBad4Lookup
    rw [← chk_gbad4, evalHist_histOfList _ (fun l => isBad12L l && (l.length == 4))
        (fun S => isBad12F S && decide (S.card = 4))
        (fun l hl => by
          rw [isBad12L_eq l, List.toFinset_card_of_nodup hl]
          by_cases h4 : l.length = 4 <;> simp [h4])
        A12List A12List_nodup]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h1 : isBad12F S = true
    · by_cases h2 : S.card = 4
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  rw [hev]
  split_ifs with hn93
  · have h := checkPow2_true chk_gbad4_tree n (by omega) (by omega)
    unfold checkGBad4Tree at h
    simp only [hn93, ↓reduceIte, beq_iff_eq] at h
    exact h.symm
  · unfold gBad4Lookup
    suffices ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.1 ≤ 93) →
        evalHist (fun k => if k == n then 1 else 0) L = 0 from this gBad4List gBad4List_le_93
    intro L
    induction L with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hL
      rcases p with ⟨k, v⟩
      have hk : k ≤ 93 := hL (k, v) List.mem_cons_self
      have hne : (k == n) = false := beq_false_of_ne (by omega)
      simp only [evalHist, hne, ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]; simp

def checkQa12 (n : ℕ) : Bool :=
  if n ≤ 462 then c12Tree.conv qa12Tree n == qTree.get n else true

lemma qa0 : checkPow2 checkQa12 6 0 = true := by decide
lemma qa1 : checkPow2 checkQa12 6 64 = true := by decide
lemma qa2 : checkPow2 checkQa12 6 128 = true := by decide
lemma qa3 : checkPow2 checkQa12 6 192 = true := by decide
lemma qa4 : checkPow2 checkQa12 6 256 = true := by decide
lemma qa5 : checkPow2 checkQa12 6 320 = true := by decide
lemma qa6 : checkPow2 checkQa12 6 384 = true := by decide
lemma qa7 : checkPow2 checkQa12 4 448 = true := by decide

lemma checkQa12_all {n : ℕ} (hn : n ≤ 462) : checkQa12 n = true := by
  by_cases h0 : n < 64
  · exact checkPow2_true qa0 n (by omega) (by omega)
  · by_cases h1 : n < 128
    · exact checkPow2_true qa1 n (by omega) (by omega)
    · by_cases h2 : n < 192
      · exact checkPow2_true qa2 n (by omega) (by omega)
      · by_cases h3 : n < 256
        · exact checkPow2_true qa3 n (by omega) (by omega)
        · by_cases h4 : n < 320
          · exact checkPow2_true qa4 n (by omega) (by omega)
          · by_cases h5 : n < 384
            · exact checkPow2_true qa5 n (by omega) (by omega)
            · by_cases h6 : n < 448
              · exact checkPow2_true qa6 n (by omega) (by omega)
              · exact checkPow2_true qa7 n (by omega) (by omega)

/-- Certified exact table: `qa12Tree.get n = qAvoid A12 n` for ALL `n ≤ 462`! -/
theorem qa12Tree_eq : ∀ n ≤ 462, qa12Tree.get n = qAvoid A12 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hchk := checkQa12_all hn
    unfold checkQa12 at hchk
    simp only [hn, ↓reduceIte, beq_iff_eq] at hchk
    rw [qTree_eq n (by omega)] at hchk
    rw [PTree.conv_eq_evalHist, ← chk_c12,
        evalHist_histOfList _ (fun _ => true) (fun _ => true) (fun _ _ => rfl) A12List A12List_nodup] at hchk
    simp only [↓reduceIte] at hchk
    change (∑ S ∈ A12.powerset, if S.sum id ≤ n then qa12Tree.get (n - S.sum id) else 0) = q n at hchk
    have hq := q_eq_sum_qAvoid A12 A12_pos n
    -- Split both sums at S = ∅ vs S ≠ ∅:
    have hempty : (∅ : Finset ℕ) ∈ A12.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    have h1 := Finset.add_sum_erase A12.powerset
      (fun S => if S.sum id ≤ n then qa12Tree.get (n - S.sum id) else 0) hempty
    have h2 := Finset.add_sum_erase A12.powerset
      (fun S => if S.sum id ≤ n then qAvoid A12 (n - S.sum id) else 0) hempty
    simp only [Finset.sum_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h1 h2
    have hrest : ∑ S ∈ A12.powerset.erase ∅, (if S.sum id ≤ n then qa12Tree.get (n - S.sum id) else 0) =
        ∑ S ∈ A12.powerset.erase ∅, (if S.sum id ≤ n then qAvoid A12 (n - S.sum id) else 0) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hSsub : S ⊆ A12 := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      have ha_pos : 0 < a := A12_pos a (hSsub ha)
      have hSpos : 0 < S.sum id := lt_of_lt_of_le ha_pos
        (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha)
      split_ifs with hle
      · exact ih (n - S.sum id) (by omega) (by omega)
      · rfl
    omega

def ub12Val (n : ℕ) : ℕ :=
  gAll12Tree.conv qa12Tree n + (if n ≤ 93 then gBad4Tree.get n else 0)

/-- Computable upper bound on `distinctCount 3 n` valid for ALL `3 ≤ n ≤ 462`! -/
theorem distinctCount_le_ub12Val {n : ℕ} (h3 : 3 ≤ n) (h462 : n ≤ 462) :
    distinctCount 3 n ≤ ub12Val n := by
  have h := distinctCount_le_good_sum A12_pos (fun S => isBad12F S = true)
    (fun _ hs => hasForb4_of_isBad12F hs) h3
  unfold ub12Val
  rw [← gBad4Tree_eq n]
  refine le_trans h (Nat.add_le_add_right ?_ _)
  rw [PTree.conv_eq_evalHist, ← chk_gall12,
      evalHist_histOfList _ (fun l => !isBad12L l) (fun S => !isBad12F S)
        (fun l _ => by rw [isBad12L_eq l]) A12List A12List_nodup]
  change (∑ S ∈ A12.powerset.filter (fun S => ¬ isBad12F S = true), _) ≤
      ∑ S ∈ A12.powerset, _
  rw [Finset.sum_filter]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro S _
  by_cases hb : isBad12F S = true
  · simp [hb]
  · have hbf : isBad12F S = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
    split_ifs with hle
    · exact (qa12Tree_eq (n - S.sum id) (by omega)).symm
    · rfl

def checkUb12 (n : ℕ) : Bool :=
  if n ≤ 462 then decide (ub12Val n ≤ qTree.get (n - 2)) else true

lemma ub0 : checkPow2 checkUb12 6 60 = true := by decide
lemma ub1 : checkPow2 checkUb12 6 124 = true := by decide
lemma ub2 : checkPow2 checkUb12 6 188 = true := by decide
lemma ub3 : checkPow2 checkUb12 6 252 = true := by decide
lemma ub4 : checkPow2 checkUb12 6 316 = true := by decide
lemma ub5 : checkPow2 checkUb12 6 380 = true := by decide
lemma ub6 : checkPow2 checkUb12 5 444 = true := by decide

/-- Complete proof for ALL `60 ≤ n ≤ 462`! -/
theorem main_60_462 {n : ℕ} (h1 : 60 ≤ n) (h2 : n ≤ 462) :
    distinctCount 3 n ≤ oddCount 3 n := by
  have hub : checkUb12 n = true := by
    by_cases c0 : n < 124
    · exact checkPow2_true ub0 n (by omega) (by omega)
    · by_cases c1 : n < 188
      · exact checkPow2_true ub1 n (by omega) (by omega)
      · by_cases c2 : n < 252
        · exact checkPow2_true ub2 n (by omega) (by omega)
        · by_cases c3 : n < 316
          · exact checkPow2_true ub3 n (by omega) (by omega)
          · by_cases c4 : n < 380
            · exact checkPow2_true ub4 n (by omega) (by omega)
            · by_cases c5 : n < 444
              · exact checkPow2_true ub5 n (by omega) (by omega)
              · exact checkPow2_true ub6 n (by omega) (by omega)
  unfold checkUb12 at hub
  simp only [h2, ↓reduceIte, decide_eq_true_eq] at hub
  rw [qTree_eq (n - 2) (by omega)] at hub
  exact (distinctCount_le_ub12Val (by omega) h2).trans (hub.trans (q_sub_two_le_oddCount (by omega)))

/- ============================================================================
   Section 6: Certified Disjoint Odd-Partition Witnesses for `21 ≤ n ≤ 59`
   ============================================================================ -/

def insSortAux (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insSortAux x ys

def insSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => insSortAux x (insSort xs)

def pairProds (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => (a * b) :: pairProds a bs

def sub2Prods : List ℕ → List ℕ
  | [] => []
  | a :: as => pairProds a as ++ sub2Prods as

def sub3Prods : List ℕ → List ℕ
  | [] => []
  | a :: as => (sub2Prods as).map (a * ·) ++ sub3Prods as

def sortedPre3 (l : List ℕ) : List ℕ := insSort (sub3Prods l)

def lexLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a == b then lexLt as bs else false

def nodupSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && nodupSorted (b :: rest)

def sumTake : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _, [] => 0
  | k + 1, x :: xs => x + sumTake k xs

def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * listProd xs

def allOddPos : List ℕ → Bool
  | [] => true
  | x :: xs => (x % 2 == 1) && allOddPos xs

def validWitness (n : ℕ) (l : List ℕ) : Bool :=
  allOddPos l && (listSum l == n) &&
  (let k := l.length
   if k == 3 then listProd l != n - 2
   else if 4 ≤ k then
     let sp := sortedPre3 l
     nodupSorted sp || (n - 2 < sumTake (k - 2) sp)
   else false)

def checkWitnesses (n : ℕ) : List (List ℕ) → Option (List ℕ) → Bool
  | [], _ => true
  | l :: ls, prev =>
    validWitness n l &&
    (let sp := sortedPre3 l
     (match prev with | none => true | some p => lexLt p sp) &&
     checkWitnesses n ls (some sp))

def checkWitnessesCnt (n : ℕ) : List (List ℕ) → Option (List ℕ) → ℕ → Bool
  | [], _, 0 => true
  | l :: ls, prev, k + 1 =>
    validWitness n l &&
    (let sp := sortedPre3 l
     (match prev with | none => true | some p => lexLt p sp) &&
     checkWitnessesCnt n ls (some sp) k)
  | _, _, _ => false

lemma checkWitnessesCnt_spec (n : ℕ) (W : List (List ℕ)) (prev : Option (List ℕ)) (k : ℕ)
    (h : checkWitnessesCnt n W prev k = true) :
    checkWitnesses n W prev = true ∧ W.length = k := by
  induction W generalizing prev k with
  | nil =>
    cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k => simp [checkWitnessesCnt] at h
  | cons l ls ih =>
    cases k with
    | zero => simp [checkWitnessesCnt] at h
    | succ k =>
      unfold checkWitnessesCnt at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hcw, hlen⟩ := ih (some (sortedPre3 l)) k h.2.2
      refine ⟨?_, by simp [hlen]⟩
      unfold checkWitnesses
      simp only [h.1, h.2.1, hcw, Bool.and_self]

def countStrictAux (acc : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => if acc.length < 4 || nodupSorted (sortedPre3 acc) then 1 else 0
  | _, 0 => 0
  | rem + 1, m + 1 =>
    countStrictAux acc (rem + 1) m +
    (if m + 1 ≤ rem + 1 then countStrictAux ((m + 1) :: acc) (rem - m) m else 0)

lemma listSum_eq (l : List ℕ) : listSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

lemma listProd_eq (l : List ℕ) : listProd l = (l : Multiset ℕ).prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [listProd, ih, ← Multiset.cons_coe, Multiset.prod_cons]

lemma allOddPos_spec {l : List ℕ} (h : allOddPos l = true) :
    ∀ x ∈ l, Odd x ∧ 0 < x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    unfold allOddPos at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨Nat.odd_iff.mpr h.1, by omega⟩
    · exact ih h.2 x hx

lemma insSortAux_coe (x : ℕ) (l : List ℕ) :
    ((insSortAux x l : List ℕ) : Multiset ℕ) = x ::ₘ (l : Multiset ℕ) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold insSortAux
    split_ifs
    · rfl
    · rw [← Multiset.cons_coe, ← Multiset.cons_coe, ih, Multiset.cons_swap]

lemma insSort_coe (l : List ℕ) :
    ((insSort l : List ℕ) : Multiset ℕ) = (l : Multiset ℕ) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [insSort, insSortAux_coe, ih]; rfl

lemma mem_insSortAux {x y : ℕ} {l : List ℕ} : y ∈ insSortAux x l ↔ y = x ∨ y ∈ l := by
  have h := congrArg (fun m : Multiset ℕ => y ∈ m) (insSortAux_coe x l)
  simpa using h

lemma pairwise_insSortAux {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insSortAux x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insSortAux]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    unfold insSortAux
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact le_trans hxy (hl.1 z hz)
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hl.2⟩
      rcases mem_insSortAux.mp hz with rfl | hz
      · omega
      · exact hl.1 z hz

lemma pairwise_insSort (l : List ℕ) : (insSort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insSort]
  | cons x xs ih => exact pairwise_insSortAux ih

lemma eq_of_pairwise_of_coe_eq {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (heq : (l₁ : Multiset ℕ) = (l₂ : Multiset ℕ)) : l₁ = l₂ :=
  (Multiset.coe_eq_coe.mp heq).eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h₁ h₂

lemma pairProds_coe (a : ℕ) (l : List ℕ) :
    ((pairProds a l : List ℕ) : Multiset ℕ) = (l : Multiset ℕ).map (a * ·) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [pairProds, ← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.map_cons, ih]

lemma sub2Prods_coe (l : List ℕ) :
    ((sub2Prods l : List ℕ) : Multiset ℕ) = ((l : Multiset ℕ).powersetCard 2).map Multiset.prod := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [sub2Prods, ← Multiset.coe_add, pairProds_coe, ih, ← Multiset.cons_coe,
        Multiset.powersetCard_cons, Multiset.map_add, Multiset.map_map, add_comm]
    congr 1
    rw [Multiset.powersetCard_one, Multiset.map_map]
    simp [Function.comp_def]

lemma sub3Prods_coe (l : List ℕ) :
    ((sub3Prods l : List ℕ) : Multiset ℕ) = ((l : Multiset ℕ).powersetCard 3).map Multiset.prod := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [sub3Prods, ← Multiset.coe_add, ← Multiset.map_coe, sub2Prods_coe, ih,
        ← Multiset.cons_coe, Multiset.powersetCard_cons, Multiset.map_add,
        Multiset.map_map, Multiset.map_map, add_comm]
    congr 1
    simp

lemma sortedPre3_coe (l : List ℕ) :
    ((sortedPre3 l : List ℕ) : Multiset ℕ) = ((l : Multiset ℕ).powersetCard 3).map Multiset.prod := by
  rw [sortedPre3, insSort_coe, sub3Prods_coe]

lemma pairwise_sortedPre3 (l : List ℕ) : (sortedPre3 l).Pairwise (· ≤ ·) :=
  pairwise_insSort _

lemma pairwise_lt_of_nodupSorted {l : List ℕ} (h : nodupSorted l = true) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      unfold nodupSorted at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have hrest := ih h.2
      rw [List.pairwise_cons] at hrest ⊢
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hrest⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.1
      · exact lt_trans h.1 (hrest.1 z hz)

lemma nodup_of_nodupSorted {l : List ℕ} (h : nodupSorted l = true) :
    (l : Multiset ℕ).Nodup := by
  rw [Multiset.coe_nodup]
  exact (pairwise_lt_of_nodupSorted h).imp ne_of_lt

lemma nodupSorted_of_pairwise_nodup {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) :
    nodupSorted l = true := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      rw [List.pairwise_cons] at hs
      rw [List.nodup_cons] at hnd
      unfold nodupSorted
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ih hs.2 hnd.2⟩
      have hab : a ≤ b := hs.1 b List.mem_cons_self
      have hne : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
      omega

lemma sumTake_le_of_multiset_le (sp : List ℕ) (hsort : sp.Pairwise (· ≤ ·)) :
    ∀ (k : ℕ) (t : Multiset ℕ), t ≤ (sp : Multiset ℕ) → t.card = k →
      sumTake k sp ≤ t.sum := by
  induction sp with
  | nil =>
    intro k t _ _
    cases k <;> simp [sumTake]
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    intro k t hle hcard
    cases k with
    | zero => simp [sumTake]
    | succ k =>
      simp only [sumTake]
      by_cases ha : a ∈ t
      · have ht' : t.erase a ≤ (rest : Multiset ℕ) := by
          have h1 : a ::ₘ t.erase a = t := Multiset.cons_erase ha
          rw [← h1, ← Multiset.cons_coe] at hle
          exact (Multiset.cons_le_cons_iff a).mp hle
        have htc : (t.erase a).card = k := by
          rw [Multiset.card_erase_of_mem ha, hcard, Nat.pred_succ]
        have hsum := Multiset.sum_erase ha
        have hih := ih hsort.2 k (t.erase a) ht' htc
        omega
      · have ht_rest : t ≤ (rest : Multiset ℕ) := by
          rw [Multiset.le_iff_count] at hle ⊢
          intro x
          have hx := hle x
          by_cases hxa : x = a
          · subst hxa
            rw [Multiset.count_eq_zero_of_notMem ha]; exact Nat.zero_le _
          · rw [← Multiset.cons_coe, Multiset.count_cons_of_ne hxa] at hx
            exact hx
        have hne : 0 < t.card := by omega
        obtain ⟨b, t', rfl⟩ := multiset_exists_cons hne
        have hb_mem : b ∈ rest := Multiset.mem_of_le ht_rest (Multiset.mem_cons_self b t')
        have hab : a ≤ b := hsort.1 b hb_mem
        have ht'_le : t' ≤ (rest : Multiset ℕ) := (Multiset.le_cons_self t' b).trans ht_rest
        have ht'_c : t'.card = k := by simp at hcard; omega
        have hih := ih hsort.2 k t' ht'_le ht'_c
        rw [Multiset.sum_cons]
        omega

lemma sumTake_pre3_le_of_count_one_ge_two {n : ℕ} {r : Nat.Partition n}
    (h1 : 2 ≤ r.parts.count 1) (hc : 4 ≤ r.parts.card)
    {sp : List ℕ} (hsort : sp.Pairwise (· ≤ ·)) (hsp : (sp : Multiset ℕ) = pre 3 r) :
    sumTake (r.parts.card - 2) sp ≤ n - 2 := by
  have hle : Multiset.replicate 2 1 ≤ r.parts := Multiset.le_count_iff_replicate_le.mp h1
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have htc : t.card = r.parts.card - 2 := by
    have := congrArg Multiset.card ht; simp at this; omega
  have htsum : t.sum = n - 2 := by
    have := congrArg Multiset.sum ht; simp [r.parts_sum] at this; omega
  have ht_pre : t ≤ (sp : Multiset ℕ) := by
    rw [hsp]
    unfold pre
    have hr : r.parts = 1 ::ₘ 1 ::ₘ t := by
      simpa [Multiset.replicate_succ, Multiset.replicate_zero] using ht
    rw [hr, Multiset.powersetCard_cons, Multiset.powersetCard_cons,
        Multiset.powersetCard_cons, Multiset.map_add, Multiset.map_add,
        Multiset.map_add, Multiset.map_add, Multiset.map_map]
    have hsub : ((t.powersetCard 1).map (1 ::ₘ ·) |>.map (1 ::ₘ ·)).map Multiset.prod = t := by
      rw [Multiset.powersetCard_one, Multiset.map_map, Multiset.map_map, Multiset.map_map]
      simp [Function.comp_def]
    rw [Multiset.map_map]
    have hsub' : Multiset.map (Multiset.prod ∘ Multiset.cons 1) (Multiset.map (Multiset.cons 1) (t.powersetCard 1)) = t := by
      rw [← Multiset.map_map]; exact hsub
    rw [hsub']
    exact (Multiset.le_add_left _ _).trans (Multiset.le_add_left _ _)
  have h := sumTake_le_of_multiset_le sp hsort (r.parts.card - 2) t ht_pre htc
  omega

lemma lexLt_irrefl (a : List ℕ) : lexLt a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lexLt, ih]

lemma lexLt_trans : ∀ a b c : List ℕ, lexLt a b = true → lexLt b c = true → lexLt a c = true
  | [], [], _, h1, _ => by simp [lexLt] at h1
  | [], _ :: _, [], _, h2 => by simp [lexLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [lexLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [lexLt] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    unfold lexLt at h1 h2 ⊢
    by_cases h1lt : a < b
    · by_cases h2lt : b < c
      · simp [show a < c by omega]
      · by_cases h2eq : b = c
        · subst h2eq; simp [h1lt]
        · simp [h2lt, h2eq] at h2
    · by_cases h1eq : a = b
      · subst h1eq
        simp only [lt_irrefl, ↓reduceIte, beq_self_eq_true] at h1
        by_cases h2lt : a < c
        · simp [h2lt]
        · by_cases h2eq : a = c
          · subst h2eq
            simp only [lt_irrefl, ↓reduceIte, beq_self_eq_true] at h2 ⊢
            exact lexLt_trans as bs cs h1 h2
          · simp [h2lt, h2eq] at h2
      · simp [h1lt, h1eq] at h1

lemma checkWitnesses_spec (n : ℕ) (W : List (List ℕ)) (prev : Option (List ℕ))
    (h : checkWitnesses n W prev = true) :
    (∀ l ∈ W, validWitness n l = true) ∧
    (W.map sortedPre3).Pairwise (fun a b => lexLt a b = true) ∧
    (match prev with | none => True | some p => ∀ l ∈ W, lexLt p (sortedPre3 l) = true) := by
  induction W generalizing prev with
  | nil =>
    refine ⟨by simp, by simp, ?_⟩
    cases prev <;> simp
  | cons l ls ih =>
    unfold checkWitnesses at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hval, hprev, hrest⟩
    obtain ⟨hvals, hpw, hgt⟩ := ih (some (sortedPre3 l)) hrest
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hval
      · exact hvals x hx
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun y hy => ?_, hpw⟩
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hgt x hx
    · cases prev with
      | none => trivial
      | some p =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hprev
        · exact lexLt_trans p (sortedPre3 l) (sortedPre3 x) hprev (hgt x hx)

/-- Soundness of a single valid witness `l`: it defines an odd partition of `n` whose `pre 3` is
disjoint from ALL partitions of `n` containing at least two `1`s! -/
lemma validWitness_sound {n : ℕ} {l : List ℕ} (hval : validWitness n l = true) :
    ∃ p : Nat.Partition n,
      p ∈ Nat.Partition.odds n ∧
      ((sortedPre3 l : List ℕ) : Multiset ℕ) = pre 3 p ∧
      ∀ r : Nat.Partition n, 2 ≤ r.parts.count 1 → pre 3 p ≠ pre 3 r := by
  unfold validWitness at hval
  simp only [Bool.and_eq_true, beq_iff_eq] at hval
  rcases hval with ⟨⟨hodd, hsum⟩, hcrit⟩
  have hodd' := allOddPos_spec hodd
  let p : Nat.Partition n :=
    ⟨(l : Multiset ℕ), fun {y} hy => (hodd' y (Multiset.mem_coe.mp hy)).2, by
      rw [Multiset.sum_coe, ← listSum_eq, hsum]⟩
  refine ⟨p, mem_odds_iff.mpr fun y hy => (hodd' y (Multiset.mem_coe.mp hy)).1,
          sortedPre3_coe l, ?_⟩
  intro r hr heq
  have hcard : (pre 3 p).card = (pre 3 r).card := congrArg Multiset.card heq
  simp only [pre, Multiset.card_map, Multiset.card_powersetCard] at hcard
  have hpcard : p.parts.card = l.length := Multiset.coe_card l
  by_cases h3 : l.length = 3
  · simp only [h3, ↓reduceIte, bne_iff_ne, ne_eq] at hcrit
    have hprod : p.parts.prod ≠ n - 2 := by
      change (l : Multiset ℕ).prod ≠ n - 2
      rwa [← listProd_eq]
    exact pre3_not_in_ge_two_ones (Or.inl ⟨hpcard.trans h3, hprod⟩) r hr heq
  · simp only [h3, ↓reduceIte] at hcrit
    by_cases h4 : 4 ≤ l.length
    · simp only [h4, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hcrit
      have hpc4 : 4 ≤ p.parts.card := hpcard ▸ h4
      have hrc4 : 4 ≤ r.parts.card := by
        by_contra hlt; push Not at hlt
        have hle1 : (r.parts.card).choose 3 ≤ 1 := by interval_cases r.parts.card <;> decide
        have hge4 : 4 ≤ (p.parts.card).choose 3 :=
          calc 4 = (4 : ℕ).choose 3 := by decide
            _ ≤ (p.parts.card).choose 3 := Nat.choose_le_choose 3 hpc4
        omega
      rcases hcrit with hnd | hst
      · have hndp : (pre 3 p).Nodup := by
          unfold pre
          change (Multiset.map Multiset.prod (Multiset.powersetCard 3 (l : Multiset ℕ))).Nodup
          rw [← sortedPre3_coe l]; exact nodup_of_nodupSorted hnd
        exact not_nodup_pre3_of_count_one_ge_two hr hrc4 (heq ▸ hndp)
      · -- Since pre 3 p = pre 3 r and p.parts.card, r.parts.card ≥ 4, their choose 3 are equal,
        -- hence p.parts.card = r.parts.card!
        have hceq : p.parts.card = r.parts.card :=
          choose_three_inj (by omega) (by omega) hcard
        have hsp_r : ((sortedPre3 l : List ℕ) : Multiset ℕ) = pre 3 r :=
          (sortedPre3_coe l).trans heq
        have hle := sumTake_pre3_le_of_count_one_ge_two hr hrc4 (pairwise_sortedPre3 l) hsp_r
        rw [← hceq, hpcard] at hle
        omega
    · simp only [h4, ↓reduceIte] at hcrit; exact Bool.noConfusion hcrit

/-- Master small-`n` lower bound: if `checkWitnesses n W none = true`, then
`q (n - 2) + W.length ≤ oddCount 3 n`! -/
theorem oddCount_ge_q_sub_two_add_witness {n : ℕ} (hn : 2 ≤ n) (W : List (List ℕ))
    (hW : checkWitnesses n W none = true) :
    q (n - 2) + W.length ≤ oddCount 3 n := by
  obtain ⟨hvals, hpw, _⟩ := checkWitnesses_spec n W none hW
  rw [oddCount_eq_card_image]
  set S1 := ((Nat.Partition.odds n).filter (fun r => 2 ≤ r.parts.count 1)).image (pre 3)
  set S2 := (W.map (fun l => ((sortedPre3 l : List ℕ) : Multiset ℕ))).toFinset
  have hS1_card : q (n - 2) ≤ S1.card := by
    refine le_trans (card_odds_ge_two_ones hn) ?_
    rw [Finset.card_image_of_injOn]
    intro p₁ hp₁ p₂ hp₂ h
    exact pre3_injOn_count_one_ge_two n (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 h
  have hnd_sp : (W.map sortedPre3).Nodup :=
    hpw.imp (fun {a b} hab heq => by subst heq; rw [lexLt_irrefl] at hab; exact Bool.noConfusion hab)
  have hnd_ms : (W.map (fun l => ((sortedPre3 l : List ℕ) : Multiset ℕ))).Nodup := by
    have hmap : W.map (fun l => ((sortedPre3 l : List ℕ) : Multiset ℕ)) =
        (W.map sortedPre3).map (fun s : List ℕ => (s : Multiset ℕ)) := by simp [List.map_map]
    rw [hmap]
    refine List.Nodup.map_on ?_ hnd_sp
    intro s₁ hs₁ s₂ hs₂ heq
    rcases List.mem_map.mp hs₁ with ⟨l₁, _, rfl⟩
    rcases List.mem_map.mp hs₂ with ⟨l₂, _, rfl⟩
    exact eq_of_pairwise_of_coe_eq (pairwise_sortedPre3 l₁) (pairwise_sortedPre3 l₂) heq
  have hS2_card : S2.card = W.length := by
    rw [List.toFinset_card_of_nodup hnd_ms, List.length_map]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm1 with ⟨r, hr, rfl⟩
    rw [List.mem_toFinset, List.mem_map] at hm2
    rcases hm2 with ⟨l, hlW, hml⟩
    obtain ⟨p, _, hp_sp, hp_disj⟩ := validWitness_sound (hvals l hlW)
    exact hp_disj r (Finset.mem_filter.mp hr).2 (hp_sp.symm.trans hml)
  have hsub1 : S1 ⊆ ((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter (fun m => ∀ x ∈ m, Odd x) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r),
      pre_odd_of_mem_odds (Finset.mem_filter.mp hr).1⟩
  have hsub2 : S2 ⊆ ((Finset.univ : Finset (Nat.Partition n)).image (pre 3)).filter (fun m => ∀ x ∈ m, Odd x) := by
    intro m hm
    rw [List.mem_toFinset, List.mem_map] at hm
    rcases hm with ⟨l, hlW, rfl⟩
    obtain ⟨p, hp_odd, hp_sp, _⟩ := validWitness_sound (hvals l hlW)
    rw [hp_sp]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p), pre_odd_of_mem_odds hp_odd⟩
  calc q (n - 2) + W.length
      ≤ S1.card + S2.card := by omega
    _ = (S1 ∪ S2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ _ := Finset.card_le_card (Finset.union_subset hsub1 hsub2)

/-- Correctness of `countStrictAux` as an upper bound on good strict partitions! -/
lemma card_good_strict_le_countStrictAux (m : ℕ) :
    ∀ (rem : ℕ) (acc : List ℕ), acc.Nodup → (∀ x ∈ acc, m < x) →
      ((Nat.Partition.distincts (rem + acc.sum)).filter (fun p =>
        (acc : Multiset ℕ) ≤ p.parts ∧
        (∀ x ∈ p.parts - (acc : Multiset ℕ), x ≤ m) ∧
        (4 ≤ p.parts.card → (pre 3 p).Nodup))).card ≤ countStrictAux acc rem m := by
  have heq_acc : ∀ (acc : List ℕ) (p : Nat.Partition (0 + acc.sum)),
      (acc : Multiset ℕ) ≤ p.parts → p.parts = (acc : Multiset ℕ) := by
    intro acc p hle
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
    have hsum := congrArg Multiset.sum hu
    rw [Multiset.sum_add, p.parts_sum, Multiset.sum_coe] at hsum
    have hu0 : u = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by
      have hxpos := p.parts_pos (hu.symm ▸ Multiset.mem_add.mpr (Or.inr hx))
      have hxle := Multiset.le_sum_of_mem hx
      omega
    rw [hu0, add_zero] at hu; exact hu
  induction m with
  | zero =>
    intro rem acc hacc _
    cases rem with
    | zero =>
      simp only [countStrictAux]
      by_cases hgood : (acc.length < 4 || nodupSorted (sortedPre3 acc)) = true
      · simp only [hgood, ↓reduceIte]
        refine Finset.card_le_one.mpr ?_
        intro p₁ hp₁ p₂ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        have h1 := heq_acc acc p₁ hp₁.2.1
        have h2 := heq_acc acc p₂ hp₂.2.1
        cases p₁; cases p₂; simp only [Nat.Partition.mk.injEq]; exact h1.trans h2.symm
      · simp only [hgood, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hgood
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ ⟨hle, _, himp⟩
        have hp := heq_acc acc p hle
        have hnd : (pre 3 p).Nodup := himp (by rw [hp, Multiset.coe_card]; exact hgood.1)
        have hsp_nd : (sortedPre3 acc).Nodup := by
          rw [← Multiset.coe_nodup, sortedPre3_coe, ← hp]; exact hnd
        have := nodupSorted_of_pairwise_nodup (pairwise_sortedPre3 acc) hsp_nd
        rw [this] at hgood; exact Bool.noConfusion hgood.2
    | succ rem =>
      simp only [countStrictAux, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨hle, hle0, _⟩
      have hpos : 0 < (p.parts - (acc : Multiset ℕ)).sum := by
        have hadd := Multiset.sub_add_cancel hle
        have hsum := congrArg Multiset.sum hadd
        rw [Multiset.sum_add, p.parts_sum, Multiset.sum_coe] at hsum
        omega
      obtain ⟨x, hx⟩ : ∃ x, x ∈ p.parts - (acc : Multiset ℕ) := by
        by_contra h; push Not at h
        have h0 : p.parts - (acc : Multiset ℕ) = 0 := Multiset.eq_zero_of_forall_notMem h
        rw [h0, Multiset.sum_zero] at hpos; omega
      have hx0 := hle0 x hx
      have hxp := p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
      omega
  | succ m ih =>
    intro rem acc hacc hgt
    cases rem with
    | zero =>
      simp only [countStrictAux]
      by_cases hgood : (acc.length < 4 || nodupSorted (sortedPre3 acc)) = true
      · simp only [hgood, ↓reduceIte]
        refine Finset.card_le_one.mpr ?_
        intro p₁ hp₁ p₂ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        have h1 := heq_acc acc p₁ hp₁.2.1
        have h2 := heq_acc acc p₂ hp₂.2.1
        cases p₁; cases p₂; simp only [Nat.Partition.mk.injEq]; exact h1.trans h2.symm
      · simp only [hgood, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hgood
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ ⟨hle, _, himp⟩
        have hp := heq_acc acc p hle
        have hnd : (pre 3 p).Nodup := himp (by rw [hp, Multiset.coe_card]; exact hgood.1)
        have hsp_nd : (sortedPre3 acc).Nodup := by
          rw [← Multiset.coe_nodup, sortedPre3_coe, ← hp]; exact hnd
        have := nodupSorted_of_pairwise_nodup (pairwise_sortedPre3 acc) hsp_nd
        rw [this] at hgood; exact Bool.noConfusion hgood.2
    | succ rem =>
      simp only [countStrictAux]
      set S := (Nat.Partition.distincts (rem + 1 + acc.sum)).filter (fun p =>
        (acc : Multiset ℕ) ≤ p.parts ∧
        (∀ x ∈ p.parts - (acc : Multiset ℕ), x ≤ m + 1) ∧
        (4 ≤ p.parts.card → (pre 3 p).Nodup))
      rw [← Finset.card_filter_add_card_filter_not (s := S) (fun p => m + 1 ∉ p.parts - (acc : Multiset ℕ))]
      apply Nat.add_le_add
      · refine le_trans ?_ (ih (rem + 1) acc hacc (fun x hx => by have := hgt x hx; omega))
        apply Finset.card_le_card
        intro p hp
        simp only [S, Finset.mem_filter] at hp ⊢
        refine ⟨hp.1.1, hp.1.2.1, fun x hx => ?_, hp.1.2.2.2⟩
        have hle := hp.1.2.2.1 x hx
        have hne : x ≠ m + 1 := fun h => hp.2 (h ▸ hx)
        omega
      · simp only [not_not]
        split_ifs with hle_m
        · have hsum_eq : rem - m + ((m + 1) :: acc).sum = rem + 1 + acc.sum := by
            simp only [List.sum_cons]; omega
          have hm_not_acc : m + 1 ∉ acc := fun h => Nat.lt_irrefl (m + 1) (hgt (m + 1) h)
          have hih := ih (rem - m) ((m + 1) :: acc) (List.nodup_cons.mpr ⟨hm_not_acc, hacc⟩)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · have := hgt x hx; omega)
          refine le_trans ?_ hih
          have hcast : ∀ p ∈ S.filter (fun p => m + 1 ∈ p.parts - (acc : Multiset ℕ)),
              (⟨p.parts, p.parts_pos, by rw [p.parts_sum, hsum_eq]⟩ :
                Nat.Partition (rem - m + ((m + 1) :: acc).sum)) ∈
              (Nat.Partition.distincts (rem - m + ((m + 1) :: acc).sum)).filter (fun q =>
                (((m + 1) :: acc : List ℕ) : Multiset ℕ) ≤ q.parts ∧
                (∀ x ∈ q.parts - (((m + 1) :: acc : List ℕ) : Multiset ℕ), x ≤ m) ∧
                (4 ≤ q.parts.card → (pre 3 q).Nodup)) := by
            intro p hp
            simp only [S, Finset.mem_filter, mem_distincts_iff] at hp ⊢
            refine ⟨hp.1.1, ?_, ?_, hp.1.2.2.2⟩
            · have hsub : (m + 1) ::ₘ (0 : Multiset ℕ) ≤ p.parts - (acc : Multiset ℕ) :=
                Multiset.singleton_le.mpr hp.2
              calc (((m + 1) :: acc : List ℕ) : Multiset ℕ)
                  = (m + 1) ::ₘ (0 : Multiset ℕ) + (acc : Multiset ℕ) := by
                    rw [← Multiset.cons_coe]; simp
                _ ≤ (p.parts - (acc : Multiset ℕ)) + (acc : Multiset ℕ) := by gcongr
                _ = p.parts := Multiset.sub_add_cancel hp.1.2.1
            · intro x hx
              have hsub2 : p.parts - (((m + 1) :: acc : List ℕ) : Multiset ℕ) =
                  (p.parts - (acc : Multiset ℕ)).erase (m + 1) := by
                ext y
                rw [← Multiset.cons_coe]
                by_cases hy : y = m + 1
                · subst hy
                  rw [Multiset.count_erase_self, Multiset.count_sub, Multiset.count_sub,
                      Multiset.count_cons_self]
                  omega
                · rw [Multiset.count_erase_of_ne hy, Multiset.count_sub, Multiset.count_sub,
                      Multiset.count_cons_of_ne hy]
              rw [hsub2] at hx
              have hxm : x ∈ p.parts - (acc : Multiset ℕ) := Multiset.mem_of_mem_erase hx
              have hle := hp.1.2.2.1 x hxm
              have hne : x ≠ m + 1 := by
                intro hEq; subst hEq
                have hc1 : p.parts.count (m + 1) ≤ 1 := Multiset.nodup_iff_count_le_one.mp hp.1.1 _
                have hc2 : 1 ≤ ((p.parts - (acc : Multiset ℕ)).erase (m + 1)).count (m + 1) :=
                  Multiset.count_pos.mpr hx
                rw [Multiset.count_erase_self, Multiset.count_sub] at hc2
                omega
              omega
          refine Finset.card_le_card_of_injOn
            (fun p => ⟨p.parts, p.parts_pos, by rw [p.parts_sum, hsum_eq]⟩) hcast ?_
          intro p₁ _ p₂ _ heq
          dsimp only at heq
          have hp : p₁.parts = p₂.parts :=
            congrArg (Nat.Partition.parts (n := rem - m + ((m + 1) :: acc).sum)) heq
          cases p₁; cases p₂; simp only [Nat.Partition.mk.injEq]; exact hp
        · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hmem
          simp only [S, Finset.mem_filter] at hp
          have hle_sum : m + 1 ≤ (p.parts - (acc : Multiset ℕ)).sum := Multiset.le_sum_of_mem hmem
          have hadd := Multiset.sub_add_cancel hp.2.1
          have hsum := congrArg Multiset.sum hadd
          rw [Multiset.sum_add, p.parts_sum, Multiset.sum_coe] at hsum
          omega

theorem distinctCount_le_countStrictAux {n : ℕ} (hn : 3 ≤ n) :
    distinctCount 3 n ≤ countStrictAux [] n n := by
  refine le_trans (distinctCount_three_le_good_strict hn) ?_
  have h := card_good_strict_le_countStrictAux n n [] List.nodup_nil (fun _ h => by cases h)
  change ((Nat.Partition.distincts n).filter (fun p =>
      (([] : List ℕ) : Multiset ℕ) ≤ p.parts ∧
      (∀ x ∈ p.parts - (([] : List ℕ) : Multiset ℕ), x ≤ n) ∧
      (4 ≤ p.parts.card → (pre 3 p).Nodup))).card ≤ countStrictAux [] n n at h
  refine le_trans ?_ h
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, Multiset.zero_le _, fun x hx => ?_, hp.2⟩
  have hmem : x ∈ p.parts := by simpa using hx
  exact p.parts_sum ▸ Multiset.le_sum_of_mem hmem

/-- Helper combining `ub12Val` and a certified disjoint witness list for `21 ≤ n ≤ 59`. -/
lemma solve_via_ub12 {n k : ℕ} (h3 : 3 ≤ n) (h462 : n ≤ 462) (W : List (List ℕ))
    (hW : checkWitnessesCnt n W none k = true)
    (hineq : ub12Val n ≤ qTree.get (n - 2) + k) :
    distinctCount 3 n ≤ oddCount 3 n := by
  obtain ⟨hcw, hlen⟩ := checkWitnessesCnt_spec n W none k hW
  rw [← hlen, qTree_eq (n - 2) (by omega)] at hineq
  exact (distinctCount_le_ub12Val h3 h462).trans
    (hineq.trans (oddCount_ge_q_sub_two_add_witness (by omega) W hcw))

/-- Helper combining `countStrictAux` and a certified disjoint witness list for `n ∈ {21,22,23,24,26,28}`. -/
lemma solve_via_exact {n k : ℕ} (h3 : 3 ≤ n) (h840 : n ≤ 840) (W : List (List ℕ))
    (hW : checkWitnessesCnt n W none k = true)
    (hineq : countStrictAux [] n n ≤ qTree.get (n - 2) + k) :
    distinctCount 3 n ≤ oddCount 3 n := by
  obtain ⟨hcw, hlen⟩ := checkWitnessesCnt_spec n W none k hW
  rw [← hlen, qTree_eq (n - 2) (by omega)] at hineq
  exact (distinctCount_le_countStrictAux h3).trans
    (hineq.trans (oddCount_ge_q_sub_two_add_witness (by omega) W hcw))

def witness_21 : List (List ℕ) := [[1, 3, 3, 3, 11], [1, 3, 3, 5, 9], [1, 3, 3, 7, 7], [1, 3, 5, 5, 7], [1, 5, 5, 5, 5], [3, 3, 3, 3, 9], [3, 3, 3, 5, 7], [1, 3, 17], [1, 5, 15], [1, 7, 13], [1, 9, 11], [3, 3, 15], [3, 5, 13], [3, 7, 11], [3, 9, 9], [5, 5, 11], [5, 7, 9], [7, 7, 7]]
lemma cw_21 : checkWitnessesCnt 21 witness_21 none 18 = true := by decide
lemma ineq_21 : countStrictAux [] 21 21 ≤ qTree.get (21 - 2) + 18 := by decide
lemma case_21 : distinctCount 3 21 ≤ oddCount 3 21 := solve_via_exact (by decide) (by decide) witness_21 cw_21 ineq_21
def witness_22 : List (List ℕ) := [[1, 3, 3, 3, 3, 3, 3, 3], [1, 3, 3, 3, 3, 9], [1, 3, 3, 3, 5, 7], [1, 3, 3, 5, 5, 5], [1, 3, 3, 15], [1, 3, 5, 13], [1, 3, 7, 11], [1, 5, 5, 11], [3, 3, 3, 3, 3, 7], [3, 3, 3, 3, 5, 5], [1, 3, 9, 9], [3, 3, 3, 13], [1, 5, 7, 9], [3, 3, 5, 11], [1, 7, 7, 7], [3, 3, 7, 9], [3, 5, 5, 9], [3, 5, 7, 7], [5, 5, 5, 7]]
lemma cw_22 : checkWitnessesCnt 22 witness_22 none 19 = true := by decide
lemma ineq_22 : countStrictAux [] 22 22 ≤ qTree.get (22 - 2) + 19 := by decide
lemma case_22 : distinctCount 3 22 ≤ oddCount 3 22 := solve_via_exact (by decide) (by decide) witness_22 cw_22 ineq_22
def witness_23 : List (List ℕ) := [[1, 3, 3, 3, 13], [1, 3, 3, 5, 11], [1, 3, 3, 7, 9], [1, 3, 5, 5, 9], [1, 3, 5, 7, 7], [1, 5, 5, 5, 7], [3, 3, 3, 3, 11], [3, 3, 3, 5, 9], [3, 3, 3, 7, 7], [3, 3, 5, 5, 7], [1, 3, 19], [3, 5, 5, 5, 5], [1, 5, 17], [1, 7, 15], [1, 9, 13], [1, 11, 11], [3, 3, 17], [3, 5, 15], [3, 7, 13], [3, 9, 11], [5, 5, 13], [5, 7, 11], [5, 9, 9], [7, 7, 9]]
lemma cw_23 : checkWitnessesCnt 23 witness_23 none 24 = true := by decide
lemma ineq_23 : countStrictAux [] 23 23 ≤ qTree.get (23 - 2) + 24 := by decide
lemma case_23 : distinctCount 3 23 ≤ oddCount 3 23 := solve_via_exact (by decide) (by decide) witness_23 cw_23 ineq_23
def witness_24 : List (List ℕ) := [[1, 3, 3, 3, 3, 3, 3, 5], [1, 3, 3, 3, 3, 11], [1, 3, 3, 3, 5, 9], [1, 3, 3, 3, 7, 7], [1, 3, 3, 5, 5, 7], [1, 3, 3, 17], [1, 3, 5, 5, 5, 5], [1, 3, 5, 15], [1, 3, 7, 13], [1, 5, 5, 13], [3, 3, 3, 3, 3, 9], [3, 3, 3, 3, 5, 7], [1, 3, 9, 11], [3, 3, 3, 5, 5, 5], [3, 3, 3, 15], [1, 5, 7, 11], [1, 5, 9, 9], [3, 3, 5, 13], [1, 7, 7, 9], [3, 3, 7, 11], [3, 5, 5, 11], [3, 3, 9, 9], [3, 5, 7, 9], [5, 5, 5, 9], [3, 7, 7, 7], [5, 5, 7, 7]]
lemma cw_24 : checkWitnessesCnt 24 witness_24 none 26 = true := by decide
lemma ineq_24 : countStrictAux [] 24 24 ≤ qTree.get (24 - 2) + 26 := by decide
lemma case_24 : distinctCount 3 24 ≤ oddCount 3 24 := solve_via_exact (by decide) (by decide) witness_24 cw_24 ineq_24
def witness_25 : List (List ℕ) := [[1, 3, 3, 3, 15], [1, 3, 3, 5, 13], [1, 3, 3, 7, 11], [1, 3, 3, 9, 9], [1, 3, 5, 5, 11], [1, 3, 5, 7, 9], [1, 3, 7, 7, 7], [1, 5, 5, 5, 9], [1, 5, 5, 7, 7], [3, 3, 3, 3, 13], [3, 3, 3, 5, 11], [1, 3, 21], [1, 5, 19], [1, 7, 17], [1, 9, 15], [1, 11, 13], [3, 3, 19], [3, 5, 17], [3, 7, 15], [3, 9, 13], [3, 11, 11], [5, 5, 15], [5, 7, 13], [5, 9, 11], [7, 7, 11], [7, 9, 9]]
lemma cw_25 : checkWitnessesCnt 25 witness_25 none 26 = true := by decide
lemma ineq_25 : ub12Val 25 ≤ qTree.get (25 - 2) + 26 := by decide
lemma case_25 : distinctCount 3 25 ≤ oddCount 3 25 := solve_via_ub12 (by decide) (by decide) witness_25 cw_25 ineq_25
def witness_26 : List (List ℕ) := [[1, 3, 3, 3, 3, 13], [1, 3, 3, 3, 5, 11], [1, 3, 3, 3, 7, 9], [1, 3, 3, 5, 5, 9], [1, 3, 3, 5, 7, 7], [1, 3, 3, 19], [1, 3, 5, 5, 5, 7], [1, 3, 5, 17], [1, 3, 7, 15], [1, 5, 5, 5, 5, 5], [1, 5, 5, 15], [3, 3, 3, 3, 3, 11], [3, 3, 3, 3, 5, 9], [1, 3, 9, 13], [3, 3, 3, 17], [1, 3, 11, 11], [1, 5, 7, 13], [1, 5, 9, 11], [3, 3, 5, 15], [1, 7, 7, 11], [1, 7, 9, 9], [3, 3, 7, 13], [3, 5, 5, 13], [3, 3, 9, 11], [3, 5, 7, 11], [5, 5, 5, 11], [3, 5, 9, 9], [3, 7, 7, 9], [5, 5, 7, 9], [5, 7, 7, 7]]
lemma cw_26 : checkWitnessesCnt 26 witness_26 none 30 = true := by decide
lemma ineq_26 : countStrictAux [] 26 26 ≤ qTree.get (26 - 2) + 30 := by decide
lemma case_26 : distinctCount 3 26 ≤ oddCount 3 26 := solve_via_exact (by decide) (by decide) witness_26 cw_26 ineq_26
def witness_27 : List (List ℕ) := [[1, 3, 3, 3, 17], [1, 3, 3, 5, 15], [1, 3, 3, 7, 13], [1, 3, 3, 9, 11], [1, 3, 5, 5, 13], [1, 3, 5, 7, 11], [1, 3, 5, 9, 9], [1, 3, 7, 7, 9], [1, 5, 5, 5, 11], [1, 5, 5, 7, 9], [3, 3, 3, 3, 15], [3, 3, 3, 5, 13], [3, 3, 3, 7, 11], [3, 3, 3, 9, 9], [1, 5, 7, 7, 7], [3, 3, 5, 5, 11], [3, 3, 5, 7, 9], [1, 3, 23], [1, 5, 21], [1, 7, 19], [1, 9, 17], [1, 11, 15], [1, 13, 13], [3, 3, 21], [3, 5, 19], [3, 7, 17], [3, 9, 15], [5, 5, 17], [3, 11, 13], [5, 7, 15], [5, 9, 13], [5, 11, 11], [7, 7, 13], [7, 9, 11], [9, 9, 9]]
lemma cw_27 : checkWitnessesCnt 27 witness_27 none 35 = true := by decide
lemma ineq_27 : ub12Val 27 ≤ qTree.get (27 - 2) + 35 := by decide
lemma case_27 : distinctCount 3 27 ≤ oddCount 3 27 := solve_via_ub12 (by decide) (by decide) witness_27 cw_27 ineq_27
def witness_28 : List (List ℕ) := [[1, 3, 3, 3, 3, 15], [1, 3, 3, 3, 5, 13], [1, 3, 3, 3, 7, 11], [1, 3, 3, 3, 9, 9], [1, 3, 3, 5, 5, 11], [1, 3, 3, 5, 7, 9], [1, 3, 3, 7, 7, 7], [1, 3, 3, 21], [1, 3, 5, 5, 5, 9], [1, 3, 5, 5, 7, 7], [1, 3, 5, 19], [1, 3, 7, 17], [1, 5, 5, 17], [1, 3, 9, 15], [3, 3, 3, 19], [1, 3, 11, 13], [1, 5, 7, 15], [1, 5, 9, 13], [3, 3, 5, 17], [1, 7, 7, 13], [1, 5, 11, 11], [1, 7, 9, 11], [3, 3, 7, 15], [3, 5, 5, 15], [1, 9, 9, 9], [3, 3, 9, 13], [3, 3, 11, 11], [3, 5, 7, 13], [5, 5, 5, 13], [3, 5, 9, 11], [3, 7, 7, 11], [5, 5, 7, 11], [3, 7, 9, 9], [5, 5, 9, 9], [5, 7, 7, 9], [7, 7, 7, 7]]
lemma cw_28 : checkWitnessesCnt 28 witness_28 none 36 = true := by decide
lemma ineq_28 : countStrictAux [] 28 28 ≤ qTree.get (28 - 2) + 36 := by decide
lemma case_28 : distinctCount 3 28 ≤ oddCount 3 28 := solve_via_exact (by decide) (by decide) witness_28 cw_28 ineq_28
def witness_29 : List (List ℕ) := [[1, 3, 3, 5, 17], [1, 3, 3, 7, 15], [1, 3, 3, 9, 13], [1, 3, 3, 11, 11], [1, 3, 5, 5, 15], [1, 3, 5, 7, 13], [1, 3, 5, 9, 11], [1, 3, 7, 7, 11], [1, 3, 7, 9, 9], [1, 5, 5, 5, 13], [1, 5, 5, 7, 11], [1, 5, 5, 9, 9], [3, 3, 3, 3, 17], [3, 3, 3, 5, 15], [3, 3, 3, 7, 13], [3, 3, 3, 9, 11], [1, 5, 7, 7, 9], [3, 3, 5, 5, 13], [3, 3, 5, 7, 11], [3, 3, 5, 9, 9], [1, 7, 7, 7, 7], [1, 3, 25], [1, 5, 23], [1, 7, 21], [1, 9, 19], [1, 11, 17], [1, 13, 15], [3, 3, 23], [3, 5, 21], [3, 7, 19], [3, 9, 17], [5, 5, 19], [3, 11, 15], [3, 13, 13], [5, 7, 17], [5, 9, 15], [5, 11, 13], [7, 7, 15], [7, 9, 13], [7, 11, 11], [9, 9, 11]]
lemma cw_29 : checkWitnessesCnt 29 witness_29 none 41 = true := by decide
lemma ineq_29 : ub12Val 29 ≤ qTree.get (29 - 2) + 41 := by decide
lemma case_29 : distinctCount 3 29 ≤ oddCount 3 29 := solve_via_ub12 (by decide) (by decide) witness_29 cw_29 ineq_29
def witness_30 : List (List ℕ) := [[1, 3, 3, 3, 3, 17], [1, 3, 3, 3, 5, 15], [1, 3, 3, 3, 7, 13], [1, 3, 3, 3, 9, 11], [1, 3, 3, 5, 5, 13], [1, 3, 3, 5, 7, 11], [1, 3, 3, 5, 9, 9], [1, 3, 3, 7, 7, 9], [1, 3, 3, 23], [1, 3, 5, 5, 5, 11], [1, 3, 5, 5, 7, 9], [1, 3, 5, 7, 7, 7], [1, 3, 5, 21], [1, 3, 7, 19], [1, 5, 5, 5, 5, 9], [1, 5, 5, 5, 7, 7], [1, 5, 5, 19], [3, 3, 3, 3, 3, 15], [3, 3, 3, 3, 5, 13], [1, 3, 9, 17], [3, 3, 3, 21], [1, 3, 11, 15], [1, 5, 7, 17], [1, 3, 13, 13], [1, 5, 9, 15], [3, 3, 5, 19], [1, 7, 7, 15], [1, 5, 11, 13], [1, 7, 9, 13], [3, 3, 7, 17], [3, 5, 5, 17], [1, 7, 11, 11], [1, 9, 9, 11], [3, 3, 9, 15], [3, 3, 11, 13], [3, 5, 7, 15], [5, 5, 5, 15], [3, 5, 9, 13], [3, 7, 7, 13], [3, 5, 11, 11], [5, 5, 7, 13], [3, 7, 9, 11], [5, 5, 9, 11], [3, 9, 9, 9], [5, 7, 7, 11], [5, 7, 9, 9], [7, 7, 7, 9]]
lemma cw_30 : checkWitnessesCnt 30 witness_30 none 47 = true := by decide
lemma ineq_30 : ub12Val 30 ≤ qTree.get (30 - 2) + 47 := by decide
lemma case_30 : distinctCount 3 30 ≤ oddCount 3 30 := solve_via_ub12 (by decide) (by decide) witness_30 cw_30 ineq_30
def witness_31 : List (List ℕ) := [[1, 3, 3, 5, 19], [1, 3, 3, 7, 17], [1, 3, 3, 9, 15], [1, 3, 3, 11, 13], [1, 3, 5, 5, 17], [1, 3, 5, 7, 15], [1, 3, 5, 9, 13], [1, 3, 5, 11, 11], [1, 3, 7, 7, 13], [1, 3, 7, 9, 11], [1, 5, 5, 5, 15], [1, 5, 5, 7, 13], [1, 5, 5, 9, 11], [3, 3, 3, 3, 19], [1, 3, 9, 9, 9], [3, 3, 3, 5, 17], [3, 3, 3, 7, 15], [3, 3, 3, 9, 13], [3, 3, 3, 11, 11], [1, 5, 7, 7, 11], [1, 5, 7, 9, 9], [3, 3, 5, 5, 15], [3, 3, 5, 7, 13], [3, 3, 5, 9, 11], [1, 7, 7, 7, 9], [3, 3, 7, 7, 11], [1, 3, 27], [1, 5, 25], [1, 7, 23], [1, 9, 21], [1, 11, 19], [1, 13, 17], [1, 15, 15], [3, 5, 23], [3, 7, 21], [3, 9, 19], [5, 5, 21], [3, 11, 17], [3, 13, 15], [5, 7, 19], [5, 9, 17], [5, 11, 15], [7, 7, 17], [5, 13, 13], [7, 9, 15], [7, 11, 13], [9, 9, 13], [9, 11, 11]]
lemma cw_31 : checkWitnessesCnt 31 witness_31 none 48 = true := by decide
lemma ineq_31 : ub12Val 31 ≤ qTree.get (31 - 2) + 48 := by decide
lemma case_31 : distinctCount 3 31 ≤ oddCount 3 31 := solve_via_ub12 (by decide) (by decide) witness_31 cw_31 ineq_31
def witness_32 : List (List ℕ) := [[1, 3, 3, 3, 3, 19], [1, 3, 3, 3, 5, 17], [1, 3, 3, 3, 7, 15], [1, 3, 3, 3, 9, 13], [1, 3, 3, 3, 11, 11], [1, 3, 3, 5, 5, 15], [1, 3, 3, 5, 7, 13], [1, 3, 3, 5, 9, 11], [1, 3, 3, 7, 7, 11], [1, 3, 3, 7, 9, 9], [1, 3, 3, 25], [1, 3, 5, 5, 5, 13], [1, 3, 5, 5, 7, 11], [1, 3, 5, 5, 9, 9], [1, 3, 5, 7, 7, 9], [1, 3, 5, 23], [1, 3, 7, 7, 7, 7], [1, 3, 7, 21], [1, 5, 5, 21], [1, 3, 9, 19], [3, 3, 3, 23], [1, 3, 11, 17], [1, 5, 7, 19], [1, 3, 13, 15], [1, 5, 9, 17], [3, 3, 5, 21], [1, 7, 7, 17], [1, 5, 11, 15], [1, 7, 9, 15], [3, 3, 7, 19], [1, 5, 13, 13], [3, 5, 5, 19], [1, 7, 11, 13], [1, 9, 9, 13], [3, 3, 9, 17], [1, 9, 11, 11], [3, 3, 11, 15], [3, 5, 7, 17], [3, 3, 13, 13], [5, 5, 5, 17], [3, 5, 9, 15], [3, 7, 7, 15], [3, 5, 11, 13], [5, 5, 7, 15], [3, 7, 9, 13], [5, 5, 9, 13], [3, 7, 11, 11], [3, 9, 9, 11], [5, 7, 7, 13], [5, 5, 11, 11], [5, 7, 9, 11], [7, 7, 7, 11], [5, 9, 9, 9], [7, 7, 9, 9]]
lemma cw_32 : checkWitnessesCnt 32 witness_32 none 54 = true := by decide
lemma ineq_32 : ub12Val 32 ≤ qTree.get (32 - 2) + 54 := by decide
lemma case_32 : distinctCount 3 32 ≤ oddCount 3 32 := solve_via_ub12 (by decide) (by decide) witness_32 cw_32 ineq_32
def witness_33 : List (List ℕ) := [[1, 3, 3, 5, 21], [1, 3, 3, 7, 19], [1, 3, 3, 9, 17], [1, 3, 3, 11, 15], [1, 3, 3, 13, 13], [1, 3, 5, 5, 19], [1, 3, 5, 7, 17], [1, 3, 5, 9, 15], [1, 3, 5, 11, 13], [1, 3, 7, 7, 15], [1, 3, 7, 9, 13], [1, 3, 7, 11, 11], [1, 5, 5, 5, 17], [1, 5, 5, 7, 15], [1, 5, 5, 9, 13], [1, 5, 5, 11, 11], [3, 3, 3, 3, 21], [1, 3, 9, 9, 11], [3, 3, 3, 5, 19], [3, 3, 3, 7, 17], [3, 3, 3, 9, 15], [3, 3, 3, 11, 13], [1, 5, 7, 7, 13], [1, 5, 7, 9, 11], [1, 5, 9, 9, 9], [3, 3, 5, 5, 17], [3, 3, 5, 7, 15], [3, 3, 5, 9, 13], [3, 3, 5, 11, 11], [1, 7, 7, 7, 11], [1, 7, 7, 9, 9], [1, 3, 29], [1, 5, 27], [1, 7, 25], [1, 9, 23], [1, 11, 21], [3, 3, 27], [1, 13, 19], [1, 15, 17], [3, 5, 25], [3, 7, 23], [3, 9, 21], [5, 5, 23], [3, 11, 19], [3, 13, 17], [3, 15, 15], [5, 7, 21], [5, 9, 19], [7, 7, 19], [5, 11, 17], [5, 13, 15], [7, 9, 17], [7, 11, 15], [7, 13, 13], [9, 9, 15], [9, 11, 13], [11, 11, 11]]
lemma cw_33 : checkWitnessesCnt 33 witness_33 none 57 = true := by decide
lemma ineq_33 : ub12Val 33 ≤ qTree.get (33 - 2) + 57 := by decide
lemma case_33 : distinctCount 3 33 ≤ oddCount 3 33 := solve_via_ub12 (by decide) (by decide) witness_33 cw_33 ineq_33
def witness_34 : List (List ℕ) := [[1, 3, 3, 3, 3, 21], [1, 3, 3, 3, 5, 19], [1, 3, 3, 3, 7, 17], [1, 3, 3, 3, 9, 15], [1, 3, 3, 3, 11, 13], [1, 3, 3, 5, 5, 17], [1, 3, 3, 5, 7, 15], [1, 3, 3, 5, 9, 13], [1, 3, 3, 5, 11, 11], [1, 3, 3, 7, 7, 13], [1, 3, 3, 7, 9, 11], [1, 3, 3, 9, 9, 9], [1, 3, 3, 27], [1, 3, 5, 5, 5, 15], [1, 3, 5, 5, 7, 13], [1, 3, 5, 5, 9, 11], [1, 3, 5, 7, 7, 11], [1, 3, 5, 7, 9, 9], [1, 3, 5, 25], [1, 3, 7, 7, 7, 9], [1, 3, 7, 23], [1, 5, 5, 5, 5, 13], [1, 5, 5, 23], [1, 3, 9, 21], [3, 3, 3, 25], [1, 3, 11, 19], [1, 5, 7, 21], [1, 3, 13, 17], [1, 3, 15, 15], [1, 5, 9, 19], [3, 3, 5, 23], [1, 7, 7, 19], [1, 5, 11, 17], [1, 7, 9, 17], [3, 3, 7, 21], [1, 5, 13, 15], [3, 5, 5, 21], [1, 7, 11, 15], [1, 9, 9, 15], [3, 3, 9, 19], [1, 7, 13, 13], [1, 9, 11, 13], [3, 3, 11, 17], [3, 5, 7, 19], [3, 3, 13, 15], [1, 11, 11, 11], [5, 5, 5, 19], [3, 5, 9, 17], [3, 7, 7, 17], [3, 5, 11, 15], [5, 5, 7, 17], [3, 7, 9, 15], [3, 5, 13, 13], [5, 5, 9, 15], [3, 7, 11, 13], [3, 9, 9, 13], [5, 7, 7, 15], [5, 5, 11, 13], [3, 9, 11, 11], [5, 7, 9, 13], [7, 7, 7, 13], [5, 7, 11, 11], [5, 9, 9, 11], [7, 7, 9, 11], [7, 9, 9, 9]]
lemma cw_34 : checkWitnessesCnt 34 witness_34 none 65 = true := by decide
lemma ineq_34 : ub12Val 34 ≤ qTree.get (34 - 2) + 65 := by decide
lemma case_34 : distinctCount 3 34 ≤ oddCount 3 34 := solve_via_ub12 (by decide) (by decide) witness_34 cw_34 ineq_34
def witness_35 : List (List ℕ) := [[1, 3, 3, 5, 23], [1, 3, 3, 7, 21], [1, 3, 3, 9, 19], [1, 3, 3, 11, 17], [1, 3, 3, 13, 15], [1, 3, 5, 5, 21], [1, 3, 5, 7, 19], [1, 3, 5, 9, 17], [1, 3, 5, 11, 15], [1, 3, 5, 13, 13], [1, 3, 7, 7, 17], [1, 3, 7, 9, 15], [1, 3, 7, 11, 13], [1, 5, 5, 5, 19], [1, 5, 5, 7, 17], [1, 5, 5, 9, 15], [1, 5, 5, 11, 13], [3, 3, 3, 3, 23], [1, 3, 9, 9, 13], [1, 3, 9, 11, 11], [3, 3, 3, 5, 21], [3, 3, 3, 7, 19], [3, 3, 3, 9, 17], [3, 3, 3, 11, 15], [3, 3, 3, 13, 13], [1, 5, 7, 7, 15], [1, 5, 7, 9, 13], [1, 5, 7, 11, 11], [1, 5, 9, 9, 11], [3, 3, 5, 5, 19], [3, 3, 5, 7, 17], [3, 3, 5, 9, 15], [3, 3, 5, 11, 13], [1, 7, 7, 7, 13], [1, 7, 7, 9, 11], [1, 7, 9, 9, 9], [3, 3, 7, 7, 15], [3, 3, 7, 9, 13], [1, 3, 31], [1, 5, 29], [1, 7, 27], [1, 9, 25], [1, 11, 23], [3, 3, 29], [1, 13, 21], [1, 15, 19], [1, 17, 17], [3, 5, 27], [3, 7, 25], [3, 9, 23], [5, 5, 25], [3, 11, 21], [3, 13, 19], [3, 15, 17], [5, 7, 23], [5, 9, 21], [7, 7, 21], [5, 11, 19], [5, 13, 17], [5, 15, 15], [7, 9, 19], [7, 11, 17], [7, 13, 15], [9, 9, 17], [9, 11, 15], [9, 13, 13], [11, 11, 13]]
lemma cw_35 : checkWitnessesCnt 35 witness_35 none 67 = true := by decide
lemma ineq_35 : ub12Val 35 ≤ qTree.get (35 - 2) + 67 := by decide
lemma case_35 : distinctCount 3 35 ≤ oddCount 3 35 := solve_via_ub12 (by decide) (by decide) witness_35 cw_35 ineq_35
def witness_36 : List (List ℕ) := [[1, 3, 3, 3, 3, 23], [1, 3, 3, 3, 5, 21], [1, 3, 3, 3, 7, 19], [1, 3, 3, 3, 9, 17], [1, 3, 3, 3, 11, 15], [1, 3, 3, 3, 13, 13], [1, 3, 3, 5, 5, 19], [1, 3, 3, 5, 7, 17], [1, 3, 3, 5, 9, 15], [1, 3, 3, 5, 11, 13], [1, 3, 3, 7, 7, 15], [1, 3, 3, 7, 9, 13], [1, 3, 3, 7, 11, 11], [1, 3, 3, 9, 9, 11], [1, 3, 3, 29], [1, 3, 5, 5, 5, 17], [1, 3, 5, 5, 7, 15], [1, 3, 5, 5, 9, 13], [1, 3, 5, 27], [1, 3, 7, 25], [1, 5, 5, 25], [1, 3, 9, 23], [3, 3, 3, 27], [1, 3, 11, 21], [1, 5, 7, 23], [1, 3, 13, 19], [1, 3, 15, 17], [1, 5, 9, 21], [3, 3, 5, 25], [1, 7, 7, 21], [1, 5, 11, 19], [1, 7, 9, 19], [3, 3, 7, 23], [1, 5, 13, 17], [1, 5, 15, 15], [3, 5, 5, 23], [1, 7, 11, 17], [1, 9, 9, 17], [3, 3, 9, 21], [1, 7, 13, 15], [1, 9, 11, 15], [3, 3, 11, 19], [3, 5, 7, 21], [1, 9, 13, 13], [3, 3, 13, 17], [1, 11, 11, 13], [5, 5, 5, 21], [3, 3, 15, 15], [3, 5, 9, 19], [3, 7, 7, 19], [3, 5, 11, 17], [5, 5, 7, 19], [3, 7, 9, 17], [3, 5, 13, 15], [5, 5, 9, 17], [3, 7, 11, 15], [3, 9, 9, 15], [5, 7, 7, 17], [3, 7, 13, 13], [5, 5, 11, 15], [3, 9, 11, 13], [5, 7, 9, 15], [5, 5, 13, 13], [7, 7, 7, 15], [3, 11, 11, 11], [5, 7, 11, 13], [5, 9, 9, 13], [7, 7, 9, 13], [5, 9, 11, 11], [7, 7, 11, 11], [7, 9, 9, 11], [9, 9, 9, 9]]
lemma cw_36 : checkWitnessesCnt 36 witness_36 none 72 = true := by decide
lemma ineq_36 : ub12Val 36 ≤ qTree.get (36 - 2) + 72 := by decide
lemma case_36 : distinctCount 3 36 ≤ oddCount 3 36 := solve_via_ub12 (by decide) (by decide) witness_36 cw_36 ineq_36
def witness_37 : List (List ℕ) := [[1, 3, 3, 5, 25], [1, 3, 3, 7, 23], [1, 3, 3, 9, 21], [1, 3, 3, 11, 19], [1, 3, 3, 13, 17], [1, 3, 3, 15, 15], [1, 3, 5, 5, 23], [1, 3, 5, 7, 21], [1, 3, 5, 9, 19], [1, 3, 5, 11, 17], [1, 3, 5, 13, 15], [1, 3, 7, 7, 19], [1, 3, 7, 9, 17], [1, 3, 7, 11, 15], [1, 3, 7, 13, 13], [1, 5, 5, 5, 21], [1, 5, 5, 7, 19], [1, 5, 5, 9, 17], [1, 5, 5, 11, 15], [1, 5, 5, 13, 13], [3, 3, 3, 3, 25], [1, 3, 9, 9, 15], [1, 3, 9, 11, 13], [3, 3, 3, 5, 23], [3, 3, 3, 7, 21], [3, 3, 3, 9, 19], [3, 3, 3, 11, 17], [3, 3, 3, 13, 15], [1, 3, 11, 11, 11], [1, 5, 7, 7, 17], [1, 5, 7, 9, 15], [1, 5, 7, 11, 13], [1, 5, 9, 9, 13], [3, 3, 5, 5, 21], [1, 5, 9, 11, 11], [3, 3, 5, 7, 19], [3, 3, 5, 9, 17], [3, 3, 5, 11, 15], [3, 3, 5, 13, 13], [1, 7, 7, 7, 15], [1, 7, 7, 9, 13], [1, 7, 7, 11, 11], [1, 7, 9, 9, 11], [3, 3, 7, 7, 17], [3, 3, 7, 9, 15], [3, 3, 7, 11, 13], [1, 9, 9, 9, 9], [1, 3, 33], [1, 5, 31], [1, 7, 29], [1, 9, 27], [1, 11, 25], [3, 3, 31], [1, 13, 23], [1, 15, 21], [1, 17, 19], [3, 5, 29], [3, 7, 27], [3, 9, 25], [3, 11, 23], [3, 13, 21], [3, 15, 19], [3, 17, 17], [5, 7, 25], [5, 9, 23], [7, 7, 23], [5, 11, 21], [5, 13, 19], [5, 15, 17], [7, 9, 21], [7, 11, 19], [9, 9, 19], [7, 13, 17], [7, 15, 15], [9, 11, 17], [9, 13, 15], [11, 11, 15], [11, 13, 13]]
lemma cw_37 : checkWitnessesCnt 37 witness_37 none 78 = true := by decide
lemma ineq_37 : ub12Val 37 ≤ qTree.get (37 - 2) + 78 := by decide
lemma case_37 : distinctCount 3 37 ≤ oddCount 3 37 := solve_via_ub12 (by decide) (by decide) witness_37 cw_37 ineq_37
def witness_38 : List (List ℕ) := [[1, 3, 3, 3, 5, 23], [1, 3, 3, 3, 7, 21], [1, 3, 3, 3, 9, 19], [1, 3, 3, 3, 11, 17], [1, 3, 3, 3, 13, 15], [1, 3, 3, 5, 5, 21], [1, 3, 3, 5, 7, 19], [1, 3, 3, 5, 9, 17], [1, 3, 3, 5, 11, 15], [1, 3, 3, 5, 13, 13], [1, 3, 3, 7, 7, 17], [1, 3, 3, 7, 9, 15], [1, 3, 3, 7, 11, 13], [1, 3, 3, 9, 9, 13], [1, 3, 3, 9, 11, 11], [1, 3, 3, 31], [1, 3, 5, 5, 5, 19], [1, 3, 5, 5, 7, 17], [1, 3, 5, 5, 9, 15], [1, 3, 5, 29], [1, 3, 7, 27], [1, 5, 5, 27], [1, 3, 9, 25], [3, 3, 3, 29], [1, 3, 11, 23], [1, 5, 7, 25], [1, 3, 13, 21], [1, 3, 15, 19], [1, 5, 9, 23], [3, 3, 5, 27], [1, 7, 7, 23], [1, 3, 17, 17], [1, 5, 11, 21], [1, 7, 9, 21], [3, 3, 7, 25], [1, 5, 13, 19], [1, 5, 15, 17], [3, 5, 5, 25], [1, 7, 11, 19], [1, 9, 9, 19], [3, 3, 9, 23], [1, 7, 13, 17], [1, 9, 11, 17], [3, 3, 11, 21], [1, 7, 15, 15], [3, 5, 7, 23], [1, 9, 13, 15], [3, 3, 13, 19], [1, 11, 11, 15], [5, 5, 5, 23], [3, 3, 15, 17], [3, 5, 9, 21], [1, 11, 13, 13], [3, 7, 7, 21], [3, 5, 11, 19], [5, 5, 7, 21], [3, 7, 9, 19], [3, 5, 13, 17], [3, 5, 15, 15], [5, 5, 9, 19], [3, 7, 11, 17], [3, 9, 9, 17], [5, 7, 7, 19], [3, 7, 13, 15], [5, 5, 11, 17], [3, 9, 11, 15], [5, 7, 9, 17], [5, 5, 13, 15], [7, 7, 7, 17], [3, 9, 13, 13], [3, 11, 11, 13], [5, 7, 11, 15], [5, 9, 9, 15], [7, 7, 9, 15], [5, 7, 13, 13], [5, 9, 11, 13], [7, 7, 11, 13], [7, 9, 9, 13], [5, 11, 11, 11], [7, 9, 11, 11], [9, 9, 9, 11]]
lemma cw_38 : checkWitnessesCnt 38 witness_38 none 81 = true := by decide
lemma ineq_38 : ub12Val 38 ≤ qTree.get (38 - 2) + 81 := by decide
lemma case_38 : distinctCount 3 38 ≤ oddCount 3 38 := solve_via_ub12 (by decide) (by decide) witness_38 cw_38 ineq_38
def witness_39 : List (List ℕ) := [[1, 3, 3, 5, 27], [1, 3, 3, 7, 25], [1, 3, 3, 9, 23], [1, 3, 3, 11, 21], [1, 3, 3, 13, 19], [1, 3, 3, 15, 17], [1, 3, 5, 5, 25], [1, 3, 5, 7, 23], [1, 3, 5, 9, 21], [1, 3, 5, 11, 19], [1, 3, 5, 13, 17], [1, 3, 5, 15, 15], [1, 3, 7, 7, 21], [1, 3, 7, 9, 19], [1, 3, 7, 11, 17], [1, 3, 7, 13, 15], [1, 5, 5, 5, 23], [1, 5, 5, 7, 21], [1, 5, 5, 9, 19], [1, 5, 5, 11, 17], [1, 5, 5, 13, 15], [3, 3, 3, 3, 27], [1, 3, 9, 9, 17], [1, 3, 9, 11, 15], [1, 3, 9, 13, 13], [3, 3, 3, 5, 25], [3, 3, 3, 7, 23], [3, 3, 3, 9, 21], [3, 3, 3, 11, 19], [3, 3, 3, 13, 17], [3, 3, 3, 15, 15], [1, 3, 11, 11, 13], [1, 5, 7, 7, 19], [1, 5, 7, 9, 17], [1, 5, 7, 11, 15], [1, 5, 7, 13, 13], [3, 3, 5, 5, 23], [1, 5, 9, 9, 15], [1, 5, 9, 11, 13], [3, 3, 5, 7, 21], [3, 3, 5, 9, 19], [3, 3, 5, 11, 17], [3, 3, 5, 13, 15], [1, 7, 7, 7, 17], [1, 7, 7, 9, 15], [1, 7, 7, 11, 13], [1, 5, 11, 11, 11], [1, 7, 9, 9, 13], [3, 3, 7, 7, 19], [1, 7, 9, 11, 11], [3, 3, 7, 9, 17], [3, 3, 7, 11, 15], [3, 3, 7, 13, 13], [3, 5, 5, 5, 21], [3, 5, 5, 7, 19], [1, 9, 9, 9, 11], [3, 3, 9, 9, 15], [3, 3, 9, 11, 13], [3, 3, 11, 11, 11], [1, 3, 35], [1, 5, 33], [1, 7, 31], [1, 9, 29], [1, 11, 27], [1, 13, 25], [1, 15, 23], [1, 17, 21], [1, 19, 19], [3, 5, 31], [3, 7, 29], [5, 5, 29], [3, 9, 27], [3, 11, 25], [3, 13, 23], [3, 15, 21], [3, 17, 19], [5, 9, 25], [7, 7, 25], [5, 11, 23], [5, 13, 21], [5, 15, 19], [5, 17, 17], [7, 9, 23], [7, 11, 21], [9, 9, 21], [7, 13, 19], [7, 15, 17], [9, 11, 19], [9, 13, 17], [9, 15, 15], [11, 11, 17], [11, 13, 15], [13, 13, 13]]
lemma cw_39 : checkWitnessesCnt 39 witness_39 none 93 = true := by decide
lemma ineq_39 : ub12Val 39 ≤ qTree.get (39 - 2) + 93 := by decide
lemma case_39 : distinctCount 3 39 ≤ oddCount 3 39 := solve_via_ub12 (by decide) (by decide) witness_39 cw_39 ineq_39
def witness_40 : List (List ℕ) := [[1, 3, 3, 3, 5, 25], [1, 3, 3, 3, 7, 23], [1, 3, 3, 3, 9, 21], [1, 3, 3, 3, 11, 19], [1, 3, 3, 3, 13, 17], [1, 3, 3, 3, 15, 15], [1, 3, 3, 5, 5, 23], [1, 3, 3, 5, 7, 21], [1, 3, 3, 5, 9, 19], [1, 3, 3, 5, 11, 17], [1, 3, 3, 5, 13, 15], [1, 3, 3, 7, 7, 19], [1, 3, 3, 7, 9, 17], [1, 3, 3, 7, 11, 15], [1, 3, 3, 7, 13, 13], [1, 3, 3, 9, 9, 15], [1, 3, 3, 9, 11, 13], [1, 3, 3, 11, 11, 11], [1, 3, 3, 33], [1, 3, 5, 5, 5, 21], [1, 3, 5, 5, 7, 19], [1, 3, 5, 5, 9, 17], [1, 3, 5, 5, 11, 15], [1, 3, 5, 5, 13, 13], [1, 3, 5, 7, 7, 17], [1, 3, 5, 7, 9, 15], [1, 3, 5, 31], [1, 3, 7, 29], [1, 5, 5, 29], [1, 3, 9, 27], [3, 3, 3, 31], [1, 3, 11, 25], [1, 5, 7, 27], [1, 3, 13, 23], [1, 3, 15, 21], [1, 5, 9, 25], [3, 3, 5, 29], [1, 7, 7, 25], [1, 3, 17, 19], [1, 5, 11, 23], [1, 7, 9, 23], [3, 3, 7, 27], [1, 5, 13, 21], [1, 5, 15, 19], [3, 5, 5, 27], [1, 7, 11, 21], [1, 9, 9, 21], [3, 3, 9, 25], [1, 5, 17, 17], [1, 7, 13, 19], [1, 9, 11, 19], [3, 3, 11, 23], [1, 7, 15, 17], [3, 5, 7, 25], [1, 9, 13, 17], [3, 3, 13, 21], [1, 11, 11, 17], [5, 5, 5, 25], [1, 9, 15, 15], [3, 3, 15, 19], [3, 5, 9, 23], [1, 11, 13, 15], [3, 7, 7, 23], [3, 3, 17, 17], [3, 5, 11, 21], [1, 13, 13, 13], [5, 5, 7, 23], [3, 7, 9, 21], [3, 5, 13, 19], [3, 5, 15, 17], [5, 5, 9, 21], [3, 7, 11, 19], [3, 9, 9, 19], [5, 7, 7, 21], [3, 7, 13, 17], [5, 5, 11, 19], [3, 9, 11, 17], [3, 7, 15, 15], [5, 7, 9, 19], [5, 5, 13, 17], [7, 7, 7, 19], [3, 9, 13, 15], [3, 11, 11, 15], [5, 5, 15, 15], [5, 7, 11, 17], [5, 9, 9, 17], [3, 11, 13, 13], [7, 7, 9, 17], [5, 7, 13, 15], [5, 9, 11, 15], [7, 7, 11, 15], [7, 9, 9, 15], [5, 9, 13, 13], [5, 11, 11, 13], [7, 7, 13, 13], [7, 9, 11, 13], [9, 9, 9, 13], [7, 11, 11, 11], [9, 9, 11, 11]]
lemma cw_40 : checkWitnessesCnt 40 witness_40 none 99 = true := by decide
lemma ineq_40 : ub12Val 40 ≤ qTree.get (40 - 2) + 99 := by decide
lemma case_40 : distinctCount 3 40 ≤ oddCount 3 40 := solve_via_ub12 (by decide) (by decide) witness_40 cw_40 ineq_40
def witness_41 : List (List ℕ) := [[1, 3, 3, 7, 27], [1, 3, 3, 9, 25], [1, 3, 3, 11, 23], [1, 3, 3, 13, 21], [1, 3, 3, 15, 19], [1, 3, 3, 17, 17], [1, 3, 5, 5, 27], [1, 3, 5, 7, 25], [1, 3, 5, 9, 23], [1, 3, 5, 11, 21], [1, 3, 5, 13, 19], [1, 3, 5, 15, 17], [1, 3, 7, 7, 23], [1, 3, 7, 9, 21], [1, 3, 7, 11, 19], [1, 3, 7, 13, 17], [1, 3, 7, 15, 15], [1, 5, 5, 5, 25], [1, 5, 5, 7, 23], [1, 5, 5, 9, 21], [1, 5, 5, 11, 19], [1, 5, 5, 13, 17], [1, 5, 5, 15, 15], [3, 3, 3, 3, 29], [1, 3, 9, 9, 19], [1, 3, 9, 11, 17], [1, 3, 9, 13, 15], [3, 3, 3, 5, 27], [3, 3, 3, 7, 25], [3, 3, 3, 9, 23], [3, 3, 3, 11, 21], [3, 3, 3, 13, 19], [3, 3, 3, 15, 17], [1, 3, 11, 11, 15], [1, 3, 11, 13, 13], [1, 5, 7, 7, 21], [1, 5, 7, 9, 19], [1, 5, 7, 11, 17], [1, 5, 7, 13, 15], [3, 3, 5, 5, 25], [1, 5, 9, 9, 17], [1, 5, 9, 11, 15], [3, 3, 5, 7, 23], [1, 5, 9, 13, 13], [3, 3, 5, 9, 21], [3, 3, 5, 11, 19], [3, 3, 5, 13, 17], [3, 3, 5, 15, 15], [1, 7, 7, 7, 19], [1, 7, 7, 9, 17], [1, 7, 7, 11, 15], [1, 7, 7, 13, 13], [1, 5, 11, 11, 13], [1, 7, 9, 9, 15], [1, 7, 9, 11, 13], [1, 7, 11, 11, 11], [1, 9, 9, 9, 13], [1, 9, 9, 11, 11], [1, 3, 37], [1, 5, 35], [1, 7, 33], [1, 9, 31], [3, 3, 35], [1, 11, 29], [1, 13, 27], [1, 15, 25], [1, 17, 23], [1, 19, 21], [3, 5, 33], [3, 7, 31], [5, 5, 31], [3, 9, 29], [3, 11, 27], [3, 13, 25], [5, 7, 29], [3, 15, 23], [3, 17, 21], [3, 19, 19], [5, 9, 27], [7, 7, 27], [5, 11, 25], [5, 13, 23], [5, 15, 21], [5, 17, 19], [7, 11, 23], [9, 9, 23], [7, 13, 21], [7, 15, 19], [7, 17, 17], [9, 11, 21], [9, 13, 19], [9, 15, 17], [11, 11, 19], [11, 13, 17], [11, 15, 15], [13, 13, 15]]
lemma cw_41 : checkWitnessesCnt 41 witness_41 none 96 = true := by decide
lemma ineq_41 : ub12Val 41 ≤ qTree.get (41 - 2) + 96 := by decide
lemma case_41 : distinctCount 3 41 ≤ oddCount 3 41 := solve_via_ub12 (by decide) (by decide) witness_41 cw_41 ineq_41
def witness_42 : List (List ℕ) := [[1, 3, 3, 3, 5, 27], [1, 3, 3, 3, 7, 25], [1, 3, 3, 3, 9, 23], [1, 3, 3, 3, 11, 21], [1, 3, 3, 3, 13, 19], [1, 3, 3, 3, 15, 17], [1, 3, 3, 5, 5, 25], [1, 3, 3, 5, 7, 23], [1, 3, 3, 5, 9, 21], [1, 3, 3, 5, 11, 19], [1, 3, 3, 5, 13, 17], [1, 3, 3, 5, 15, 15], [1, 3, 3, 7, 7, 21], [1, 3, 3, 7, 9, 19], [1, 3, 3, 7, 11, 17], [1, 3, 3, 7, 13, 15], [1, 3, 3, 9, 9, 17], [1, 3, 3, 9, 11, 15], [1, 3, 3, 9, 13, 13], [1, 3, 3, 11, 11, 13], [1, 3, 3, 35], [1, 3, 5, 5, 5, 23], [1, 3, 5, 5, 7, 21], [1, 3, 5, 5, 9, 19], [1, 3, 5, 5, 11, 17], [1, 3, 5, 33], [1, 3, 7, 31], [1, 5, 5, 31], [1, 3, 9, 29], [3, 3, 3, 33], [1, 3, 11, 27], [1, 5, 7, 29], [1, 3, 13, 25], [1, 3, 15, 23], [1, 5, 9, 27], [3, 3, 5, 31], [1, 7, 7, 27], [1, 3, 17, 21], [1, 5, 11, 25], [1, 3, 19, 19], [1, 7, 9, 25], [3, 3, 7, 29], [1, 5, 13, 23], [1, 5, 15, 21], [3, 5, 5, 29], [1, 7, 11, 23], [1, 9, 9, 23], [3, 3, 9, 27], [1, 5, 17, 19], [1, 7, 13, 21], [1, 9, 11, 21], [3, 3, 11, 25], [1, 7, 15, 19], [3, 5, 7, 27], [1, 9, 13, 19], [3, 3, 13, 23], [1, 7, 17, 17], [1, 11, 11, 19], [5, 5, 5, 27], [1, 9, 15, 17], [3, 3, 15, 21], [3, 5, 9, 25], [1, 11, 13, 17], [3, 7, 7, 25], [3, 3, 17, 19], [1, 11, 15, 15], [3, 5, 11, 23], [1, 13, 13, 15], [5, 5, 7, 25], [3, 7, 9, 23], [3, 5, 13, 21], [3, 5, 15, 19], [5, 5, 9, 23], [3, 7, 11, 21], [3, 9, 9, 21], [5, 7, 7, 23], [3, 5, 17, 17], [3, 7, 13, 19], [5, 5, 11, 21], [3, 9, 11, 19], [3, 7, 15, 17], [5, 7, 9, 21], [5, 5, 13, 19], [7, 7, 7, 21], [3, 9, 13, 17], [3, 11, 11, 17], [5, 5, 15, 17], [5, 7, 11, 19], [3, 9, 15, 15], [5, 9, 9, 19], [3, 11, 13, 15], [7, 7, 9, 19], [5, 7, 13, 17], [5, 9, 11, 17], [3, 13, 13, 13], [5, 7, 15, 15], [7, 7, 11, 17], [7, 9, 9, 17], [5, 9, 13, 15], [5, 11, 11, 15], [7, 7, 13, 15], [7, 9, 11, 15], [5, 11, 13, 13], [9, 9, 9, 15], [7, 9, 13, 13], [7, 11, 11, 13], [9, 9, 11, 13], [9, 11, 11, 11]]
lemma cw_42 : checkWitnessesCnt 42 witness_42 none 108 = true := by decide
lemma ineq_42 : ub12Val 42 ≤ qTree.get (42 - 2) + 108 := by decide
lemma case_42 : distinctCount 3 42 ≤ oddCount 3 42 := solve_via_ub12 (by decide) (by decide) witness_42 cw_42 ineq_42
def witness_43 : List (List ℕ) := [[1, 3, 3, 7, 29], [1, 3, 3, 9, 27], [1, 3, 3, 11, 25], [1, 3, 3, 13, 23], [1, 3, 3, 15, 21], [1, 3, 3, 17, 19], [1, 3, 5, 5, 29], [1, 3, 5, 7, 27], [1, 3, 5, 9, 25], [1, 3, 5, 11, 23], [1, 3, 5, 13, 21], [1, 3, 5, 15, 19], [1, 3, 5, 17, 17], [1, 3, 7, 7, 25], [1, 3, 7, 9, 23], [1, 3, 7, 11, 21], [1, 3, 7, 13, 19], [1, 3, 7, 15, 17], [1, 5, 5, 5, 27], [1, 5, 5, 7, 25], [1, 5, 5, 9, 23], [1, 5, 5, 11, 21], [1, 5, 5, 13, 19], [1, 5, 5, 15, 17], [3, 3, 3, 3, 31], [1, 3, 9, 9, 21], [1, 3, 9, 11, 19], [1, 3, 9, 13, 17], [3, 3, 3, 5, 29], [1, 3, 9, 15, 15], [3, 3, 3, 7, 27], [3, 3, 3, 9, 25], [3, 3, 3, 11, 23], [3, 3, 3, 13, 21], [3, 3, 3, 15, 19], [3, 3, 3, 17, 17], [1, 3, 11, 11, 17], [1, 3, 11, 13, 15], [1, 5, 7, 7, 23], [1, 5, 7, 9, 21], [1, 5, 7, 11, 19], [1, 5, 7, 13, 17], [1, 5, 7, 15, 15], [1, 3, 13, 13, 13], [3, 3, 5, 5, 27], [1, 5, 9, 9, 19], [1, 5, 9, 11, 17], [3, 3, 5, 7, 25], [1, 5, 9, 13, 15], [3, 3, 5, 9, 23], [3, 3, 5, 11, 21], [3, 3, 5, 13, 19], [3, 3, 5, 15, 17], [1, 7, 7, 7, 21], [1, 7, 7, 9, 19], [1, 7, 7, 11, 17], [1, 7, 7, 13, 15], [1, 5, 11, 11, 15], [1, 5, 11, 13, 13], [1, 7, 9, 9, 17], [3, 3, 7, 7, 23], [1, 7, 9, 11, 15], [3, 3, 7, 9, 21], [1, 7, 9, 13, 13], [3, 3, 7, 11, 19], [1, 7, 11, 11, 13], [1, 9, 9, 9, 15], [1, 9, 9, 11, 13], [1, 9, 11, 11, 11], [1, 3, 39], [1, 5, 37], [1, 7, 35], [1, 9, 33], [3, 3, 37], [1, 11, 31], [1, 13, 29], [1, 15, 27], [1, 17, 25], [1, 19, 23], [1, 21, 21], [3, 5, 35], [3, 7, 33], [5, 5, 33], [3, 9, 31], [3, 11, 29], [3, 13, 27], [5, 7, 31], [3, 15, 25], [3, 17, 23], [3, 19, 21], [5, 9, 29], [7, 7, 29], [5, 11, 27], [5, 13, 25], [7, 9, 27], [5, 15, 23], [5, 17, 21], [5, 19, 19], [7, 11, 25], [9, 9, 25], [7, 13, 23], [7, 15, 21], [7, 17, 19], [9, 11, 23], [9, 13, 21], [11, 11, 21], [9, 15, 19], [9, 17, 17], [11, 13, 19], [11, 15, 17], [13, 13, 17], [13, 15, 15]]
lemma cw_43 : checkWitnessesCnt 43 witness_43 none 112 = true := by decide
lemma ineq_43 : ub12Val 43 ≤ qTree.get (43 - 2) + 112 := by decide
lemma case_43 : distinctCount 3 43 ≤ oddCount 3 43 := solve_via_ub12 (by decide) (by decide) witness_43 cw_43 ineq_43
def witness_44 : List (List ℕ) := [[1, 3, 3, 3, 7, 27], [1, 3, 3, 3, 9, 25], [1, 3, 3, 3, 11, 23], [1, 3, 3, 3, 13, 21], [1, 3, 3, 3, 15, 19], [1, 3, 3, 3, 17, 17], [1, 3, 3, 5, 5, 27], [1, 3, 3, 5, 7, 25], [1, 3, 3, 5, 9, 23], [1, 3, 3, 5, 11, 21], [1, 3, 3, 5, 13, 19], [1, 3, 3, 5, 15, 17], [1, 3, 3, 7, 7, 23], [1, 3, 3, 7, 9, 21], [1, 3, 3, 7, 11, 19], [1, 3, 3, 7, 13, 17], [1, 3, 3, 7, 15, 15], [1, 3, 3, 9, 9, 19], [1, 3, 3, 9, 11, 17], [1, 3, 3, 9, 13, 15], [1, 3, 3, 37], [1, 3, 5, 35], [1, 3, 7, 33], [1, 5, 5, 33], [1, 3, 9, 31], [3, 3, 3, 35], [1, 3, 11, 29], [1, 5, 7, 31], [1, 3, 13, 27], [1, 3, 15, 25], [1, 5, 9, 29], [3, 3, 5, 33], [1, 7, 7, 29], [1, 3, 17, 23], [1, 5, 11, 27], [1, 3, 19, 21], [1, 7, 9, 27], [3, 3, 7, 31], [1, 5, 13, 25], [1, 5, 15, 23], [3, 5, 5, 31], [1, 7, 11, 25], [1, 9, 9, 25], [3, 3, 9, 29], [1, 5, 17, 21], [1, 7, 13, 23], [1, 5, 19, 19], [1, 9, 11, 23], [3, 3, 11, 27], [1, 7, 15, 21], [3, 5, 7, 29], [1, 9, 13, 21], [3, 3, 13, 25], [1, 7, 17, 19], [1, 11, 11, 21], [5, 5, 5, 29], [1, 9, 15, 19], [3, 3, 15, 23], [3, 5, 9, 27], [1, 11, 13, 19], [3, 7, 7, 27], [1, 9, 17, 17], [3, 3, 17, 21], [1, 11, 15, 17], [3, 5, 11, 25], [1, 13, 13, 17], [3, 3, 19, 19], [5, 5, 7, 27], [3, 7, 9, 25], [1, 13, 15, 15], [3, 5, 13, 23], [3, 5, 15, 21], [5, 5, 9, 25], [3, 7, 11, 23], [3, 9, 9, 23], [5, 7, 7, 25], [3, 5, 17, 19], [3, 7, 13, 21], [5, 5, 11, 23], [3, 9, 11, 21], [3, 7, 15, 19], [5, 7, 9, 23], [5, 5, 13, 21], [7, 7, 7, 23], [3, 9, 13, 19], [3, 7, 17, 17], [3, 11, 11, 19], [5, 5, 15, 19], [5, 7, 11, 21], [3, 9, 15, 17], [5, 9, 9, 21], [5, 5, 17, 17], [3, 11, 13, 17], [7, 7, 9, 21], [5, 7, 13, 19], [3, 11, 15, 15], [5, 9, 11, 19], [3, 13, 13, 15], [5, 7, 15, 17], [7, 7, 11, 19], [7, 9, 9, 19], [5, 9, 13, 17], [5, 11, 11, 17], [7, 7, 13, 17], [5, 9, 15, 15], [7, 9, 11, 17], [5, 11, 13, 15], [9, 9, 9, 17], [7, 7, 15, 15], [7, 9, 13, 15], [5, 13, 13, 13], [7, 11, 11, 15], [9, 9, 11, 15], [7, 11, 13, 13], [9, 9, 13, 13], [9, 11, 11, 13], [11, 11, 11, 11]]
lemma cw_44 : checkWitnessesCnt 44 witness_44 none 117 = true := by decide
lemma ineq_44 : ub12Val 44 ≤ qTree.get (44 - 2) + 117 := by decide
lemma case_44 : distinctCount 3 44 ≤ oddCount 3 44 := solve_via_ub12 (by decide) (by decide) witness_44 cw_44 ineq_44
def witness_45 : List (List ℕ) := [[1, 3, 3, 7, 31], [1, 3, 3, 9, 29], [1, 3, 3, 11, 27], [1, 3, 3, 13, 25], [1, 3, 3, 15, 23], [1, 3, 3, 17, 21], [1, 3, 3, 19, 19], [1, 3, 5, 5, 31], [1, 3, 5, 7, 29], [1, 3, 5, 9, 27], [1, 3, 5, 11, 25], [1, 3, 5, 13, 23], [1, 3, 5, 15, 21], [1, 3, 5, 17, 19], [1, 3, 7, 7, 27], [1, 3, 7, 9, 25], [1, 3, 7, 11, 23], [1, 3, 7, 13, 21], [1, 3, 7, 15, 19], [1, 3, 7, 17, 17], [1, 5, 5, 5, 29], [1, 5, 5, 7, 27], [1, 5, 5, 9, 25], [1, 5, 5, 11, 23], [1, 5, 5, 13, 21], [1, 5, 5, 15, 19], [1, 5, 5, 17, 17], [3, 3, 3, 3, 33], [1, 3, 9, 9, 23], [1, 3, 9, 11, 21], [1, 3, 9, 13, 19], [3, 3, 3, 5, 31], [1, 3, 9, 15, 17], [3, 3, 3, 7, 29], [3, 3, 3, 9, 27], [3, 3, 3, 11, 25], [3, 3, 3, 13, 23], [3, 3, 3, 15, 21], [3, 3, 3, 17, 19], [1, 3, 11, 11, 19], [1, 3, 11, 13, 17], [1, 3, 11, 15, 15], [1, 5, 7, 7, 25], [1, 5, 7, 9, 23], [1, 5, 7, 11, 21], [1, 5, 7, 13, 19], [1, 5, 7, 15, 17], [1, 3, 13, 13, 15], [3, 3, 5, 5, 29], [1, 5, 9, 9, 21], [1, 5, 9, 11, 19], [3, 3, 5, 7, 27], [1, 5, 9, 13, 17], [1, 5, 9, 15, 15], [1, 7, 7, 7, 23], [1, 7, 7, 9, 21], [1, 7, 7, 11, 19], [1, 7, 7, 13, 17], [1, 7, 7, 15, 15], [1, 5, 11, 11, 17], [1, 5, 11, 13, 15], [1, 7, 9, 9, 19], [1, 7, 9, 11, 17], [1, 7, 9, 13, 15], [1, 5, 13, 13, 13], [1, 7, 11, 11, 15], [1, 7, 11, 13, 13], [1, 9, 9, 9, 17], [1, 9, 9, 11, 15], [1, 9, 9, 13, 13], [1, 9, 11, 11, 13], [1, 11, 11, 11, 11], [1, 3, 41], [1, 5, 39], [1, 7, 37], [1, 9, 35], [3, 3, 39], [1, 11, 33], [1, 13, 31], [1, 15, 29], [1, 17, 27], [1, 19, 25], [1, 21, 23], [3, 5, 37], [3, 7, 35], [5, 5, 35], [3, 9, 33], [3, 11, 31], [3, 13, 29], [5, 7, 33], [3, 15, 27], [3, 17, 25], [3, 19, 23], [3, 21, 21], [5, 9, 31], [7, 7, 31], [5, 11, 29], [5, 13, 27], [7, 9, 29], [5, 15, 25], [5, 17, 23], [5, 19, 21], [7, 11, 27], [9, 9, 27], [7, 13, 25], [7, 15, 23], [9, 11, 25], [7, 17, 21], [7, 19, 19], [9, 13, 23], [11, 11, 23], [9, 15, 21], [9, 17, 19], [11, 13, 21], [11, 15, 19], [11, 17, 17], [13, 13, 19], [13, 15, 17], [15, 15, 15]]
lemma cw_45 : checkWitnessesCnt 45 witness_45 none 119 = true := by decide
lemma ineq_45 : ub12Val 45 ≤ qTree.get (45 - 2) + 119 := by decide
lemma case_45 : distinctCount 3 45 ≤ oddCount 3 45 := solve_via_ub12 (by decide) (by decide) witness_45 cw_45 ineq_45
def witness_46 : List (List ℕ) := [[1, 3, 3, 3, 7, 29], [1, 3, 3, 3, 9, 27], [1, 3, 3, 3, 11, 25], [1, 3, 3, 3, 13, 23], [1, 3, 3, 3, 15, 21], [1, 3, 3, 3, 17, 19], [1, 3, 3, 5, 5, 29], [1, 3, 3, 5, 7, 27], [1, 3, 3, 5, 9, 25], [1, 3, 3, 5, 11, 23], [1, 3, 3, 5, 13, 21], [1, 3, 3, 39], [1, 3, 5, 37], [1, 3, 7, 35], [1, 5, 5, 35], [1, 3, 9, 33], [3, 3, 3, 37], [1, 3, 11, 31], [1, 5, 7, 33], [1, 3, 13, 29], [1, 3, 15, 27], [1, 5, 9, 31], [3, 3, 5, 35], [1, 7, 7, 31], [1, 3, 17, 25], [1, 5, 11, 29], [1, 3, 19, 23], [1, 3, 21, 21], [1, 7, 9, 29], [3, 3, 7, 33], [1, 5, 13, 27], [1, 5, 15, 25], [3, 5, 5, 33], [1, 7, 11, 27], [1, 9, 9, 27], [3, 3, 9, 31], [1, 5, 17, 23], [1, 7, 13, 25], [1, 5, 19, 21], [1, 9, 11, 25], [3, 3, 11, 29], [1, 7, 15, 23], [3, 5, 7, 31], [1, 9, 13, 23], [3, 3, 13, 27], [1, 7, 17, 21], [1, 11, 11, 23], [5, 5, 5, 31], [1, 7, 19, 19], [1, 9, 15, 21], [3, 3, 15, 25], [3, 5, 9, 29], [1, 11, 13, 21], [3, 7, 7, 29], [1, 9, 17, 19], [3, 3, 17, 23], [1, 11, 15, 19], [3, 5, 11, 27], [1, 13, 13, 19], [3, 3, 19, 21], [5, 5, 7, 29], [1, 11, 17, 17], [3, 7, 9, 27], [1, 13, 15, 17], [3, 5, 13, 25], [1, 15, 15, 15], [3, 5, 15, 23], [5, 5, 9, 27], [3, 7, 11, 25], [3, 9, 9, 25], [5, 7, 7, 27], [3, 5, 17, 21], [3, 7, 13, 23], [5, 5, 11, 25], [3, 5, 19, 19], [3, 9, 11, 23], [3, 7, 15, 21], [5, 7, 9, 25], [5, 5, 13, 23], [7, 7, 7, 25], [3, 9, 13, 21], [3, 7, 17, 19], [3, 11, 11, 21], [5, 5, 15, 21], [5, 7, 11, 23], [3, 9, 15, 19], [5, 9, 9, 23], [5, 5, 17, 19], [3, 11, 13, 19], [7, 7, 9, 23], [5, 7, 13, 21], [3, 9, 17, 17], [3, 11, 15, 17], [5, 9, 11, 21], [3, 13, 13, 17], [5, 7, 15, 19], [7, 7, 11, 21], [7, 9, 9, 21], [3, 13, 15, 15], [5, 9, 13, 19], [5, 7, 17, 17], [5, 11, 11, 19], [7, 7, 13, 19], [5, 9, 15, 17], [7, 9, 11, 19], [5, 11, 13, 17], [9, 9, 9, 19], [7, 7, 15, 17], [7, 9, 13, 17], [5, 11, 15, 15], [5, 13, 13, 15], [7, 11, 11, 17], [9, 9, 11, 17], [7, 9, 15, 15], [7, 11, 13, 15], [9, 9, 13, 15], [9, 11, 11, 15], [7, 13, 13, 13], [9, 11, 13, 13], [11, 11, 11, 13]]
lemma cw_46 : checkWitnessesCnt 46 witness_46 none 120 = true := by decide
lemma ineq_46 : ub12Val 46 ≤ qTree.get (46 - 2) + 120 := by decide
lemma case_46 : distinctCount 3 46 ≤ oddCount 3 46 := solve_via_ub12 (by decide) (by decide) witness_46 cw_46 ineq_46
def witness_47 : List (List ℕ) := [[1, 3, 3, 7, 33], [1, 3, 3, 9, 31], [1, 3, 3, 11, 29], [1, 3, 3, 13, 27], [1, 3, 3, 15, 25], [1, 3, 3, 17, 23], [1, 3, 3, 19, 21], [1, 3, 5, 5, 33], [1, 3, 5, 7, 31], [1, 3, 5, 9, 29], [1, 3, 5, 11, 27], [1, 3, 5, 13, 25], [1, 3, 5, 15, 23], [1, 3, 5, 17, 21], [1, 3, 5, 19, 19], [1, 3, 7, 7, 29], [1, 3, 7, 9, 27], [1, 3, 7, 11, 25], [1, 3, 7, 13, 23], [1, 3, 7, 15, 21], [1, 3, 7, 17, 19], [1, 5, 5, 5, 31], [1, 5, 5, 7, 29], [1, 5, 5, 9, 27], [1, 5, 5, 11, 25], [1, 5, 5, 13, 23], [1, 5, 5, 15, 21], [1, 5, 5, 17, 19], [3, 3, 3, 3, 35], [1, 3, 9, 9, 25], [1, 3, 9, 11, 23], [1, 3, 9, 13, 21], [3, 3, 3, 5, 33], [1, 3, 9, 15, 19], [1, 3, 9, 17, 17], [3, 3, 3, 7, 31], [3, 3, 3, 9, 29], [3, 3, 3, 11, 27], [3, 3, 3, 13, 25], [3, 3, 3, 15, 23], [3, 3, 3, 17, 21], [1, 3, 11, 11, 21], [1, 3, 11, 13, 19], [1, 3, 11, 15, 17], [1, 5, 7, 7, 27], [1, 5, 7, 9, 25], [1, 5, 7, 11, 23], [1, 5, 7, 13, 21], [1, 5, 7, 15, 19], [1, 5, 7, 17, 17], [1, 3, 13, 13, 17], [1, 3, 13, 15, 15], [1, 5, 9, 9, 23], [1, 5, 9, 11, 21], [1, 5, 9, 13, 19], [1, 5, 9, 15, 17], [1, 7, 7, 7, 25], [1, 7, 7, 9, 23], [1, 7, 7, 11, 21], [1, 7, 7, 13, 19], [1, 7, 7, 15, 17], [1, 5, 11, 11, 19], [1, 5, 11, 13, 17], [1, 5, 11, 15, 15], [1, 7, 9, 9, 21], [1, 7, 9, 11, 19], [1, 7, 9, 13, 17], [1, 7, 9, 15, 15], [1, 5, 13, 13, 15], [1, 7, 11, 11, 17], [1, 7, 11, 13, 15], [1, 9, 9, 9, 19], [1, 9, 9, 11, 17], [1, 9, 9, 13, 15], [1, 7, 13, 13, 13], [1, 9, 11, 11, 15], [1, 9, 11, 13, 13], [1, 11, 11, 11, 13], [1, 3, 43], [1, 5, 41], [1, 7, 39], [1, 9, 37], [3, 3, 41], [1, 11, 35], [1, 13, 33], [1, 15, 31], [1, 17, 29], [1, 19, 27], [1, 21, 25], [1, 23, 23], [3, 5, 39], [3, 7, 37], [5, 5, 37], [3, 9, 35], [3, 11, 33], [3, 13, 31], [5, 7, 35], [3, 15, 29], [3, 17, 27], [3, 19, 25], [3, 21, 23], [5, 9, 33], [7, 7, 33], [5, 11, 31], [5, 13, 29], [7, 9, 31], [5, 15, 27], [5, 17, 25], [5, 19, 23], [5, 21, 21], [7, 11, 29], [9, 9, 29], [7, 13, 27], [7, 15, 25], [9, 11, 27], [7, 17, 23], [7, 19, 21], [9, 13, 25], [11, 11, 25], [9, 15, 23], [9, 17, 21], [9, 19, 19], [11, 13, 23], [11, 15, 21], [13, 13, 21], [11, 17, 19], [13, 15, 19], [13, 17, 17], [15, 15, 17]]
lemma cw_47 : checkWitnessesCnt 47 witness_47 none 129 = true := by decide
lemma ineq_47 : ub12Val 47 ≤ qTree.get (47 - 2) + 129 := by decide
lemma case_47 : distinctCount 3 47 ≤ oddCount 3 47 := solve_via_ub12 (by decide) (by decide) witness_47 cw_47 ineq_47
def witness_48 : List (List ℕ) := [[1, 3, 3, 3, 7, 31], [1, 3, 3, 3, 9, 29], [1, 3, 3, 3, 11, 27], [1, 3, 3, 3, 13, 25], [1, 3, 3, 3, 15, 23], [1, 3, 3, 3, 17, 21], [1, 3, 3, 3, 19, 19], [1, 3, 3, 5, 5, 31], [1, 3, 3, 5, 7, 29], [1, 3, 3, 5, 9, 27], [1, 3, 3, 5, 11, 25], [1, 3, 3, 5, 13, 23], [1, 3, 3, 5, 15, 21], [1, 3, 3, 5, 17, 19], [1, 3, 3, 7, 7, 27], [1, 3, 3, 41], [1, 3, 5, 39], [1, 3, 7, 37], [1, 5, 5, 37], [1, 3, 9, 35], [3, 3, 3, 39], [1, 3, 11, 33], [1, 5, 7, 35], [1, 3, 13, 31], [1, 3, 15, 29], [1, 5, 9, 33], [3, 3, 5, 37], [1, 7, 7, 33], [1, 3, 17, 27], [1, 5, 11, 31], [1, 3, 19, 25], [1, 3, 21, 23], [1, 7, 9, 31], [3, 3, 7, 35], [1, 5, 13, 29], [1, 5, 15, 27], [3, 5, 5, 35], [1, 7, 11, 29], [1, 9, 9, 29], [3, 3, 9, 33], [1, 5, 17, 25], [1, 7, 13, 27], [1, 5, 19, 23], [1, 9, 11, 27], [3, 3, 11, 31], [1, 5, 21, 21], [1, 7, 15, 25], [3, 5, 7, 33], [1, 9, 13, 25], [3, 3, 13, 29], [1, 7, 17, 23], [1, 11, 11, 25], [5, 5, 5, 33], [1, 7, 19, 21], [1, 9, 15, 23], [3, 3, 15, 27], [3, 5, 9, 31], [1, 11, 13, 23], [3, 7, 7, 31], [1, 9, 17, 21], [3, 3, 17, 25], [1, 11, 15, 21], [3, 5, 11, 29], [1, 13, 13, 21], [1, 9, 19, 19], [3, 3, 19, 23], [5, 5, 7, 31], [1, 11, 17, 19], [3, 3, 21, 21], [3, 7, 9, 29], [1, 13, 15, 19], [3, 5, 13, 27], [1, 13, 17, 17], [1, 15, 15, 17], [3, 5, 15, 25], [5, 5, 9, 29], [3, 7, 11, 27], [3, 9, 9, 27], [5, 7, 7, 29], [3, 5, 17, 23], [3, 7, 13, 25], [5, 5, 11, 27], [3, 5, 19, 21], [3, 9, 11, 25], [3, 7, 15, 23], [5, 7, 9, 27], [5, 5, 13, 25], [7, 7, 7, 27], [3, 9, 13, 23], [3, 7, 17, 21], [3, 11, 11, 23], [5, 5, 15, 23], [5, 7, 11, 25], [3, 7, 19, 19], [3, 9, 15, 21], [5, 9, 9, 25], [5, 5, 17, 21], [3, 11, 13, 21], [7, 7, 9, 25], [5, 7, 13, 23], [3, 9, 17, 19], [5, 5, 19, 19], [3, 11, 15, 19], [5, 9, 11, 23], [3, 13, 13, 19], [5, 7, 15, 21], [7, 7, 11, 23], [3, 11, 17, 17], [7, 9, 9, 23], [3, 13, 15, 17], [5, 9, 13, 21], [5, 7, 17, 19], [5, 11, 11, 21], [7, 7, 13, 21], [3, 15, 15, 15], [5, 9, 15, 19], [7, 9, 11, 21], [5, 11, 13, 19], [9, 9, 9, 21], [7, 7, 15, 19], [5, 9, 17, 17], [7, 9, 13, 19], [5, 11, 15, 17], [7, 7, 17, 17], [5, 13, 13, 17], [7, 11, 11, 19], [9, 9, 11, 19], [7, 9, 15, 17], [5, 13, 15, 15], [7, 11, 13, 17], [9, 9, 13, 17], [9, 11, 11, 17], [7, 11, 15, 15], [7, 13, 13, 15], [9, 9, 15, 15], [9, 11, 13, 15], [11, 11, 11, 15], [9, 13, 13, 13], [11, 11, 13, 13]]
lemma cw_48 : checkWitnessesCnt 48 witness_48 none 139 = true := by decide
lemma ineq_48 : ub12Val 48 ≤ qTree.get (48 - 2) + 139 := by decide
lemma case_48 : distinctCount 3 48 ≤ oddCount 3 48 := solve_via_ub12 (by decide) (by decide) witness_48 cw_48 ineq_48
def witness_49 : List (List ℕ) := [[1, 3, 3, 7, 35], [1, 3, 3, 9, 33], [1, 3, 3, 11, 31], [1, 3, 3, 13, 29], [1, 3, 3, 15, 27], [1, 3, 3, 17, 25], [1, 3, 3, 19, 23], [1, 3, 3, 21, 21], [1, 3, 5, 5, 35], [1, 3, 5, 7, 33], [1, 3, 5, 9, 31], [1, 3, 5, 11, 29], [1, 3, 5, 13, 27], [1, 3, 5, 15, 25], [1, 3, 5, 17, 23], [1, 3, 5, 19, 21], [1, 3, 7, 7, 31], [1, 3, 7, 9, 29], [1, 3, 7, 11, 27], [1, 3, 7, 13, 25], [1, 3, 7, 15, 23], [1, 3, 7, 17, 21], [1, 3, 7, 19, 19], [1, 5, 5, 5, 33], [1, 5, 5, 7, 31], [1, 5, 5, 9, 29], [1, 5, 5, 11, 27], [1, 5, 5, 13, 25], [1, 5, 5, 15, 23], [1, 5, 5, 17, 21], [1, 5, 5, 19, 19], [1, 3, 9, 9, 27], [1, 3, 9, 11, 25], [1, 3, 9, 13, 23], [1, 3, 9, 15, 21], [1, 3, 9, 17, 19], [1, 3, 11, 11, 23], [1, 3, 11, 13, 21], [1, 3, 11, 15, 19], [1, 3, 11, 17, 17], [1, 5, 7, 7, 29], [1, 5, 7, 9, 27], [1, 5, 7, 11, 25], [1, 5, 7, 13, 23], [1, 5, 7, 15, 21], [1, 5, 7, 17, 19], [1, 3, 13, 13, 19], [1, 3, 13, 15, 17], [1, 3, 15, 15, 15], [1, 5, 9, 9, 25], [1, 5, 9, 11, 23], [1, 5, 9, 13, 21], [1, 5, 9, 15, 19], [1, 5, 9, 17, 17], [1, 7, 7, 7, 27], [1, 7, 7, 9, 25], [1, 7, 7, 11, 23], [1, 7, 7, 13, 21], [1, 7, 7, 15, 19], [1, 7, 7, 17, 17], [1, 5, 11, 11, 21], [1, 5, 11, 13, 19], [1, 5, 11, 15, 17], [1, 7, 9, 9, 23], [1, 7, 9, 11, 21], [1, 7, 9, 13, 19], [1, 7, 9, 15, 17], [1, 5, 13, 13, 17], [1, 5, 13, 15, 15], [1, 7, 11, 11, 19], [1, 7, 11, 13, 17], [1, 7, 11, 15, 15], [1, 9, 9, 9, 21], [1, 9, 9, 11, 19], [1, 9, 9, 13, 17], [1, 7, 13, 13, 15], [1, 3, 45], [1, 5, 43], [1, 7, 41], [1, 9, 39], [3, 3, 43], [1, 11, 37], [1, 13, 35], [1, 15, 33], [1, 17, 31], [1, 19, 29], [1, 21, 27], [1, 23, 25], [3, 5, 41], [3, 7, 39], [5, 5, 39], [3, 9, 37], [3, 11, 35], [3, 13, 33], [5, 7, 37], [3, 15, 31], [3, 17, 29], [3, 19, 27], [3, 21, 25], [3, 23, 23], [7, 7, 35], [5, 11, 33], [5, 13, 31], [7, 9, 33], [5, 15, 29], [5, 17, 27], [5, 19, 25], [7, 11, 31], [5, 21, 23], [9, 9, 31], [7, 13, 29], [7, 15, 27], [9, 11, 29], [7, 17, 25], [7, 19, 23], [7, 21, 21], [9, 13, 27], [11, 11, 27], [9, 15, 25], [9, 17, 23], [11, 13, 25], [9, 19, 21], [11, 15, 23], [13, 13, 23], [11, 17, 21], [11, 19, 19], [13, 15, 21], [13, 17, 19], [15, 15, 19], [15, 17, 17]]
lemma cw_49 : checkWitnessesCnt 49 witness_49 none 130 = true := by decide
lemma ineq_49 : ub12Val 49 ≤ qTree.get (49 - 2) + 130 := by decide
lemma case_49 : distinctCount 3 49 ≤ oddCount 3 49 := solve_via_ub12 (by decide) (by decide) witness_49 cw_49 ineq_49
def witness_50 : List (List ℕ) := [[1, 3, 3, 43], [1, 3, 5, 41], [1, 3, 7, 39], [1, 5, 5, 39], [1, 3, 9, 37], [3, 3, 3, 41], [1, 3, 11, 35], [1, 5, 7, 37], [1, 3, 13, 33], [1, 3, 15, 31], [1, 5, 9, 35], [3, 3, 5, 39], [1, 7, 7, 35], [1, 3, 17, 29], [1, 5, 11, 33], [1, 3, 19, 27], [1, 3, 21, 25], [1, 7, 9, 33], [3, 3, 7, 37], [1, 5, 13, 31], [1, 3, 23, 23], [1, 5, 15, 29], [3, 5, 5, 37], [1, 7, 11, 31], [1, 9, 9, 31], [3, 3, 9, 35], [1, 5, 17, 27], [1, 7, 13, 29], [1, 5, 19, 25], [1, 9, 11, 29], [3, 3, 11, 33], [1, 5, 21, 23], [1, 7, 15, 27], [3, 5, 7, 35], [1, 9, 13, 27], [3, 3, 13, 31], [1, 7, 17, 25], [1, 11, 11, 27], [5, 5, 5, 35], [1, 7, 19, 23], [1, 9, 15, 25], [3, 3, 15, 29], [3, 5, 9, 33], [1, 11, 13, 25], [1, 7, 21, 21], [3, 7, 7, 33], [1, 9, 17, 23], [3, 3, 17, 27], [1, 11, 15, 23], [3, 5, 11, 31], [1, 13, 13, 23], [1, 9, 19, 21], [3, 3, 19, 25], [5, 5, 7, 33], [1, 11, 17, 21], [3, 3, 21, 23], [3, 7, 9, 31], [1, 13, 15, 21], [3, 5, 13, 29], [1, 11, 19, 19], [1, 13, 17, 19], [1, 15, 15, 19], [3, 5, 15, 27], [5, 5, 9, 31], [3, 7, 11, 29], [3, 9, 9, 29], [5, 7, 7, 31], [1, 15, 17, 17], [3, 5, 17, 25], [3, 7, 13, 27], [5, 5, 11, 29], [3, 5, 19, 23], [3, 9, 11, 27], [3, 5, 21, 21], [3, 7, 15, 25], [5, 7, 9, 29], [5, 5, 13, 27], [7, 7, 7, 29], [3, 9, 13, 25], [3, 7, 17, 23], [3, 11, 11, 25], [5, 5, 15, 25], [5, 7, 11, 27], [3, 7, 19, 21], [3, 9, 15, 23], [5, 9, 9, 27], [5, 5, 17, 23], [3, 11, 13, 23], [7, 7, 9, 27], [5, 7, 13, 25], [3, 9, 17, 21], [5, 5, 19, 21], [3, 11, 15, 21], [5, 9, 11, 25], [3, 13, 13, 21], [3, 9, 19, 19], [5, 7, 15, 23], [7, 7, 11, 25], [3, 11, 17, 19], [7, 9, 9, 25], [3, 13, 15, 19], [5, 9, 13, 23], [5, 7, 17, 21], [5, 11, 11, 23], [7, 7, 13, 23], [3, 13, 17, 17], [5, 7, 19, 19], [3, 15, 15, 17], [5, 9, 15, 21], [7, 9, 11, 23], [5, 11, 13, 21], [9, 9, 9, 23], [7, 7, 15, 21], [5, 9, 17, 19], [7, 9, 13, 21], [5, 11, 15, 19], [7, 7, 17, 19], [5, 13, 13, 19], [7, 11, 11, 21], [9, 9, 11, 21], [5, 11, 17, 17], [7, 9, 15, 19], [5, 13, 15, 17], [7, 11, 13, 19], [9, 9, 13, 19], [7, 9, 17, 17], [9, 11, 11, 19], [5, 15, 15, 15], [7, 11, 15, 17], [7, 13, 13, 17], [9, 9, 15, 17], [9, 11, 13, 17], [7, 13, 15, 15], [9, 11, 15, 15]]
lemma cw_50 : checkWitnessesCnt 50 witness_50 none 134 = true := by decide
lemma ineq_50 : ub12Val 50 ≤ qTree.get (50 - 2) + 134 := by decide
lemma case_50 : distinctCount 3 50 ≤ oddCount 3 50 := solve_via_ub12 (by decide) (by decide) witness_50 cw_50 ineq_50
def witness_51 : List (List ℕ) := [[1, 3, 3, 7, 37], [1, 3, 3, 9, 35], [1, 3, 3, 11, 33], [1, 3, 3, 13, 31], [1, 3, 3, 15, 29], [1, 3, 3, 17, 27], [1, 3, 3, 19, 25], [1, 3, 3, 21, 23], [1, 3, 5, 5, 37], [1, 3, 5, 7, 35], [1, 3, 5, 9, 33], [1, 3, 5, 11, 31], [1, 3, 5, 13, 29], [1, 3, 5, 15, 27], [1, 3, 5, 17, 25], [1, 3, 5, 19, 23], [1, 3, 5, 21, 21], [1, 3, 7, 7, 33], [1, 3, 7, 9, 31], [1, 3, 7, 11, 29], [1, 3, 7, 13, 27], [1, 3, 7, 15, 25], [1, 3, 7, 17, 23], [1, 3, 7, 19, 21], [1, 5, 5, 5, 35], [1, 5, 5, 7, 33], [1, 5, 5, 9, 31], [1, 5, 5, 11, 29], [1, 5, 5, 13, 27], [1, 5, 5, 15, 25], [1, 5, 5, 17, 23], [1, 5, 5, 19, 21], [1, 3, 9, 9, 29], [1, 3, 9, 11, 27], [1, 3, 9, 13, 25], [1, 3, 9, 15, 23], [1, 3, 9, 17, 21], [1, 3, 9, 19, 19], [1, 3, 11, 11, 25], [1, 3, 11, 13, 23], [1, 3, 11, 15, 21], [1, 3, 11, 17, 19], [1, 5, 7, 7, 31], [1, 5, 7, 9, 29], [1, 5, 7, 11, 27], [1, 5, 7, 13, 25], [1, 5, 7, 15, 23], [1, 5, 7, 17, 21], [1, 5, 7, 19, 19], [1, 3, 13, 13, 21], [1, 3, 13, 15, 19], [1, 3, 13, 17, 17], [1, 3, 15, 15, 17], [1, 5, 9, 9, 27], [1, 5, 9, 11, 25], [1, 5, 9, 13, 23], [1, 5, 9, 15, 21], [1, 5, 9, 17, 19], [1, 7, 7, 7, 29], [1, 7, 7, 9, 27], [1, 7, 7, 11, 25], [1, 7, 7, 13, 23], [1, 7, 7, 15, 21], [1, 5, 11, 11, 23], [1, 5, 11, 13, 21], [1, 5, 11, 15, 19], [1, 5, 11, 17, 17], [1, 5, 13, 13, 19], [1, 5, 13, 15, 17], [1, 5, 15, 15, 15], [1, 3, 47], [1, 5, 45], [1, 7, 43], [1, 9, 41], [3, 3, 45], [1, 11, 39], [1, 13, 37], [1, 15, 35], [1, 17, 33], [1, 19, 31], [1, 21, 29], [1, 23, 27], [1, 25, 25], [3, 5, 43], [3, 7, 41], [5, 5, 41], [3, 9, 39], [3, 11, 37], [3, 13, 35], [3, 15, 33], [3, 17, 31], [3, 19, 29], [5, 9, 37], [3, 21, 27], [3, 23, 25], [7, 7, 37], [5, 11, 35], [5, 13, 33], [7, 9, 35], [5, 15, 31], [5, 17, 29], [7, 11, 33], [5, 19, 27], [5, 21, 25], [5, 23, 23], [9, 9, 33], [7, 13, 31], [7, 15, 29], [9, 11, 31], [7, 17, 27], [7, 19, 25], [7, 21, 23], [9, 13, 29], [11, 11, 29], [9, 15, 27], [9, 17, 25], [11, 13, 27], [9, 19, 23], [9, 21, 21], [11, 15, 25], [13, 13, 25], [11, 17, 23], [11, 19, 21], [13, 15, 23], [13, 17, 21], [13, 19, 19], [15, 15, 21], [15, 17, 19], [17, 17, 17]]
lemma cw_51 : checkWitnessesCnt 51 witness_51 none 129 = true := by decide
lemma ineq_51 : ub12Val 51 ≤ qTree.get (51 - 2) + 129 := by decide
lemma case_51 : distinctCount 3 51 ≤ oddCount 3 51 := solve_via_ub12 (by decide) (by decide) witness_51 cw_51 ineq_51
def witness_52 : List (List ℕ) := [[1, 3, 3, 45], [1, 3, 5, 43], [1, 3, 7, 41], [1, 5, 5, 41], [1, 3, 9, 39], [3, 3, 3, 43], [1, 3, 11, 37], [1, 5, 7, 39], [1, 3, 13, 35], [1, 3, 15, 33], [1, 5, 9, 37], [3, 3, 5, 41], [1, 7, 7, 37], [1, 3, 17, 31], [1, 5, 11, 35], [1, 3, 19, 29], [1, 3, 21, 27], [1, 7, 9, 35], [3, 3, 7, 39], [1, 5, 13, 33], [1, 3, 23, 25], [1, 5, 15, 31], [3, 5, 5, 39], [1, 7, 11, 33], [1, 9, 9, 33], [3, 3, 9, 37], [1, 5, 17, 29], [1, 7, 13, 31], [1, 5, 19, 27], [1, 9, 11, 31], [3, 3, 11, 35], [1, 5, 21, 25], [1, 7, 15, 29], [3, 5, 7, 37], [1, 5, 23, 23], [1, 9, 13, 29], [3, 3, 13, 33], [1, 7, 17, 27], [1, 11, 11, 29], [5, 5, 5, 37], [1, 7, 19, 25], [1, 9, 15, 27], [3, 3, 15, 31], [3, 5, 9, 35], [1, 11, 13, 27], [1, 7, 21, 23], [3, 7, 7, 35], [1, 9, 17, 25], [3, 3, 17, 29], [1, 11, 15, 25], [3, 5, 11, 33], [1, 13, 13, 25], [1, 9, 19, 23], [3, 3, 19, 27], [5, 5, 7, 35], [1, 11, 17, 23], [1, 9, 21, 21], [3, 3, 21, 25], [3, 7, 9, 33], [1, 13, 15, 23], [3, 5, 13, 31], [3, 3, 23, 23], [1, 11, 19, 21], [1, 13, 17, 21], [1, 15, 15, 21], [3, 5, 15, 29], [5, 5, 9, 33], [3, 7, 11, 31], [3, 9, 9, 31], [5, 7, 7, 33], [1, 13, 19, 19], [1, 15, 17, 19], [3, 5, 17, 27], [3, 7, 13, 29], [5, 5, 11, 31], [3, 5, 19, 25], [1, 17, 17, 17], [3, 9, 11, 29], [3, 5, 21, 23], [3, 7, 15, 27], [5, 7, 9, 31], [5, 5, 13, 29], [7, 7, 7, 31], [3, 9, 13, 27], [3, 7, 17, 25], [3, 11, 11, 27], [5, 5, 15, 27], [5, 7, 11, 29], [3, 7, 19, 23], [3, 9, 15, 25], [5, 9, 9, 29], [5, 5, 17, 25], [3, 11, 13, 25], [3, 7, 21, 21], [7, 7, 9, 29], [5, 7, 13, 27], [3, 9, 17, 23], [5, 5, 19, 23], [3, 11, 15, 23], [5, 9, 11, 27], [3, 13, 13, 23], [3, 9, 19, 21], [5, 5, 21, 21], [5, 7, 15, 25], [7, 7, 11, 27], [3, 11, 17, 21], [3, 13, 15, 21], [5, 9, 13, 25], [5, 7, 17, 23], [5, 11, 11, 25], [3, 11, 19, 19], [7, 7, 13, 25], [3, 13, 17, 19], [5, 7, 19, 21], [3, 15, 15, 19], [5, 9, 15, 23], [5, 11, 13, 23], [7, 7, 15, 23], [3, 15, 17, 17], [5, 9, 17, 21], [5, 11, 15, 21], [5, 13, 13, 21], [5, 9, 19, 19], [5, 11, 17, 19], [5, 13, 15, 19], [5, 13, 17, 17], [5, 15, 15, 17]]
lemma cw_52 : checkWitnessesCnt 52 witness_52 none 127 = true := by decide
lemma ineq_52 : ub12Val 52 ≤ qTree.get (52 - 2) + 127 := by decide
lemma case_52 : distinctCount 3 52 ≤ oddCount 3 52 := solve_via_ub12 (by decide) (by decide) witness_52 cw_52 ineq_52
def witness_53 : List (List ℕ) := [[1, 3, 3, 9, 37], [1, 3, 3, 11, 35], [1, 3, 3, 13, 33], [1, 3, 3, 15, 31], [1, 3, 3, 17, 29], [1, 3, 3, 19, 27], [1, 3, 3, 21, 25], [1, 3, 3, 23, 23], [1, 3, 5, 5, 39], [1, 3, 5, 7, 37], [1, 3, 5, 9, 35], [1, 3, 5, 11, 33], [1, 3, 5, 13, 31], [1, 3, 5, 15, 29], [1, 3, 5, 17, 27], [1, 3, 5, 19, 25], [1, 3, 5, 21, 23], [1, 3, 7, 7, 35], [1, 3, 7, 9, 33], [1, 3, 7, 11, 31], [1, 3, 7, 13, 29], [1, 3, 7, 15, 27], [1, 3, 7, 17, 25], [1, 3, 7, 19, 23], [1, 3, 7, 21, 21], [1, 5, 5, 5, 37], [1, 5, 5, 7, 35], [1, 5, 5, 9, 33], [1, 5, 5, 11, 31], [1, 5, 5, 13, 29], [1, 5, 5, 15, 27], [1, 5, 5, 17, 25], [1, 5, 5, 19, 23], [1, 5, 5, 21, 21], [1, 3, 9, 9, 31], [1, 3, 9, 11, 29], [1, 3, 9, 13, 27], [1, 3, 9, 15, 25], [1, 3, 9, 17, 23], [1, 3, 9, 19, 21], [1, 3, 11, 11, 27], [1, 3, 11, 13, 25], [1, 3, 11, 15, 23], [1, 3, 11, 17, 21], [1, 3, 11, 19, 19], [1, 5, 7, 7, 33], [1, 5, 7, 9, 31], [1, 5, 7, 11, 29], [1, 5, 7, 13, 27], [1, 5, 7, 15, 25], [1, 5, 7, 17, 23], [1, 5, 7, 19, 21], [1, 3, 13, 13, 23], [1, 3, 13, 15, 21], [1, 3, 13, 17, 19], [1, 3, 15, 15, 19], [1, 5, 9, 9, 29], [1, 3, 15, 17, 17], [1, 3, 49], [1, 5, 47], [1, 7, 45], [1, 9, 43], [3, 3, 47], [1, 11, 41], [1, 13, 39], [1, 15, 37], [1, 17, 35], [1, 19, 33], [1, 21, 31], [1, 23, 29], [1, 25, 27], [3, 7, 43], [5, 5, 43], [3, 9, 41], [3, 11, 39], [5, 7, 41], [3, 13, 37], [3, 15, 35], [3, 17, 33], [5, 9, 39], [3, 19, 31], [3, 21, 29], [3, 23, 27], [3, 25, 25], [7, 7, 39], [5, 11, 37], [5, 13, 35], [7, 9, 37], [5, 15, 33], [5, 17, 31], [7, 11, 35], [5, 19, 29], [5, 21, 27], [5, 23, 25], [7, 13, 33], [7, 15, 31], [9, 11, 33], [7, 17, 29], [7, 19, 27], [9, 13, 31], [7, 21, 25], [7, 23, 23], [11, 11, 31], [9, 15, 29], [9, 17, 27], [11, 13, 29], [9, 19, 25], [9, 21, 23], [11, 15, 27], [13, 13, 27], [11, 17, 25], [11, 19, 23], [11, 21, 21], [13, 15, 25], [13, 17, 23], [15, 15, 23], [13, 19, 21], [15, 17, 21], [15, 19, 19], [17, 17, 19]]
lemma cw_53 : checkWitnessesCnt 53 witness_53 none 120 = true := by decide
lemma ineq_53 : ub12Val 53 ≤ qTree.get (53 - 2) + 120 := by decide
lemma case_53 : distinctCount 3 53 ≤ oddCount 3 53 := solve_via_ub12 (by decide) (by decide) witness_53 cw_53 ineq_53
def witness_54 : List (List ℕ) := [[1, 3, 3, 47], [1, 3, 5, 45], [1, 3, 7, 43], [1, 5, 5, 43], [1, 3, 9, 41], [3, 3, 3, 45], [1, 3, 11, 39], [1, 5, 7, 41], [1, 3, 13, 37], [1, 3, 15, 35], [1, 5, 9, 39], [3, 3, 5, 43], [1, 7, 7, 39], [1, 3, 17, 33], [1, 5, 11, 37], [1, 3, 19, 31], [1, 3, 21, 29], [1, 7, 9, 37], [3, 3, 7, 41], [1, 5, 13, 35], [1, 3, 23, 27], [1, 3, 25, 25], [1, 5, 15, 33], [3, 5, 5, 41], [1, 7, 11, 35], [1, 9, 9, 35], [3, 3, 9, 39], [1, 5, 17, 31], [1, 7, 13, 33], [1, 5, 19, 29], [1, 9, 11, 33], [3, 3, 11, 37], [1, 5, 21, 27], [1, 7, 15, 31], [3, 5, 7, 39], [1, 5, 23, 25], [1, 9, 13, 31], [3, 3, 13, 35], [1, 7, 17, 29], [1, 11, 11, 31], [5, 5, 5, 39], [1, 7, 19, 27], [1, 9, 15, 29], [3, 3, 15, 33], [3, 5, 9, 37], [1, 11, 13, 29], [1, 7, 21, 25], [3, 7, 7, 37], [1, 9, 17, 27], [3, 3, 17, 31], [1, 7, 23, 23], [1, 11, 15, 27], [3, 5, 11, 35], [1, 13, 13, 27], [1, 9, 19, 25], [3, 3, 19, 29], [5, 5, 7, 37], [1, 11, 17, 25], [1, 9, 21, 23], [3, 3, 21, 27], [3, 7, 9, 35], [1, 13, 15, 25], [3, 5, 13, 33], [3, 3, 23, 25], [1, 11, 19, 23], [1, 13, 17, 23], [1, 15, 15, 23], [3, 5, 15, 31], [5, 5, 9, 35], [1, 11, 21, 21], [3, 7, 11, 33], [3, 9, 9, 33], [5, 7, 7, 35], [1, 13, 19, 21], [1, 15, 17, 21], [3, 5, 17, 29], [3, 7, 13, 31], [5, 5, 11, 33], [1, 15, 19, 19], [3, 5, 19, 27], [1, 17, 17, 19], [3, 9, 11, 31], [3, 5, 21, 25], [3, 7, 15, 29], [5, 7, 9, 33], [5, 5, 13, 31], [3, 5, 23, 23], [3, 9, 13, 29], [3, 7, 17, 27], [3, 11, 11, 29], [5, 5, 15, 29], [3, 7, 19, 25], [3, 9, 15, 27], [5, 5, 17, 27], [3, 11, 13, 27], [3, 7, 21, 23], [3, 9, 17, 25], [5, 5, 19, 25], [3, 11, 15, 25], [3, 13, 13, 25], [3, 9, 19, 23], [5, 5, 21, 23], [3, 11, 17, 23], [3, 9, 21, 21], [3, 13, 15, 23], [3, 11, 19, 21], [3, 13, 17, 21], [3, 15, 15, 21], [3, 13, 19, 19], [3, 15, 17, 19], [3, 17, 17, 17]]
lemma cw_54 : checkWitnessesCnt 54 witness_54 none 111 = true := by decide
lemma ineq_54 : ub12Val 54 ≤ qTree.get (54 - 2) + 111 := by decide
lemma case_54 : distinctCount 3 54 ≤ oddCount 3 54 := solve_via_ub12 (by decide) (by decide) witness_54 cw_54 ineq_54
def witness_55 : List (List ℕ) := [[1, 3, 3, 9, 39], [1, 3, 3, 11, 37], [1, 3, 3, 13, 35], [1, 3, 3, 15, 33], [1, 3, 3, 17, 31], [1, 3, 3, 19, 29], [1, 3, 3, 21, 27], [1, 3, 3, 23, 25], [1, 3, 5, 5, 41], [1, 3, 5, 7, 39], [1, 3, 5, 9, 37], [1, 3, 5, 11, 35], [1, 3, 5, 13, 33], [1, 3, 5, 15, 31], [1, 3, 5, 17, 29], [1, 3, 5, 19, 27], [1, 3, 5, 21, 25], [1, 3, 5, 23, 23], [1, 3, 7, 7, 37], [1, 3, 7, 9, 35], [1, 3, 7, 11, 33], [1, 3, 7, 13, 31], [1, 3, 7, 15, 29], [1, 3, 7, 17, 27], [1, 3, 7, 19, 25], [1, 3, 7, 21, 23], [1, 3, 9, 9, 33], [1, 3, 9, 11, 31], [1, 3, 9, 13, 29], [1, 3, 9, 15, 27], [1, 3, 9, 17, 25], [1, 3, 9, 19, 23], [1, 3, 9, 21, 21], [1, 3, 11, 11, 29], [1, 3, 51], [1, 5, 49], [1, 7, 47], [1, 9, 45], [3, 3, 49], [1, 11, 43], [1, 13, 41], [1, 15, 39], [1, 17, 37], [1, 19, 35], [1, 21, 33], [3, 5, 47], [1, 23, 31], [1, 25, 29], [1, 27, 27], [3, 7, 45], [5, 5, 45], [3, 9, 43], [3, 11, 41], [5, 7, 43], [3, 13, 39], [3, 15, 37], [3, 17, 35], [5, 9, 41], [3, 19, 33], [3, 21, 31], [3, 23, 29], [7, 7, 41], [3, 25, 27], [5, 11, 39], [5, 13, 37], [7, 9, 39], [5, 15, 35], [5, 17, 33], [7, 11, 37], [5, 19, 31], [9, 9, 37], [5, 21, 29], [5, 23, 27], [5, 25, 25], [7, 13, 35], [7, 15, 33], [7, 17, 31], [7, 19, 29], [9, 13, 33], [7, 21, 27], [11, 11, 33], [7, 23, 25], [9, 15, 31], [11, 13, 31], [9, 17, 29], [9, 19, 27], [9, 21, 25], [9, 23, 23], [11, 15, 29], [13, 13, 29], [11, 17, 27], [11, 19, 25], [13, 15, 27], [11, 21, 23], [13, 17, 25], [15, 15, 25], [13, 19, 23], [13, 21, 21], [15, 17, 23], [15, 19, 21], [17, 17, 21], [17, 19, 19]]
lemma cw_55 : checkWitnessesCnt 55 witness_55 none 102 = true := by decide
lemma ineq_55 : ub12Val 55 ≤ qTree.get (55 - 2) + 102 := by decide
lemma case_55 : distinctCount 3 55 ≤ oddCount 3 55 := solve_via_ub12 (by decide) (by decide) witness_55 cw_55 ineq_55
def witness_56 : List (List ℕ) := [[1, 3, 3, 49], [1, 3, 5, 47], [1, 3, 7, 45], [1, 5, 5, 45], [1, 3, 9, 43], [3, 3, 3, 47], [1, 3, 11, 41], [1, 5, 7, 43], [1, 3, 13, 39], [1, 3, 15, 37], [1, 5, 9, 41], [3, 3, 5, 45], [1, 7, 7, 41], [1, 3, 17, 35], [1, 5, 11, 39], [1, 3, 19, 33], [1, 3, 21, 31], [1, 7, 9, 39], [3, 3, 7, 43], [1, 5, 13, 37], [1, 3, 23, 29], [1, 3, 25, 27], [1, 5, 15, 35], [3, 5, 5, 43], [1, 7, 11, 37], [1, 9, 9, 37], [3, 3, 9, 41], [1, 5, 17, 33], [1, 7, 13, 35], [1, 5, 19, 31], [1, 9, 11, 35], [3, 3, 11, 39], [1, 5, 21, 29], [1, 7, 15, 33], [3, 5, 7, 41], [1, 5, 23, 27], [1, 9, 13, 33], [3, 3, 13, 37], [1, 7, 17, 31], [1, 11, 11, 33], [1, 5, 25, 25], [1, 7, 19, 29], [1, 9, 15, 31], [3, 3, 15, 35], [3, 5, 9, 39], [1, 11, 13, 31], [1, 7, 21, 27], [3, 7, 7, 39], [1, 9, 17, 29], [3, 3, 17, 33], [1, 7, 23, 25], [1, 11, 15, 29], [3, 5, 11, 37], [1, 13, 13, 29], [1, 9, 19, 27], [3, 3, 19, 31], [1, 11, 17, 27], [1, 9, 21, 25], [3, 3, 21, 29], [3, 7, 9, 37], [1, 13, 15, 27], [3, 5, 13, 35], [1, 9, 23, 23], [3, 3, 23, 27], [1, 11, 19, 25], [1, 13, 17, 25], [3, 3, 25, 25], [1, 15, 15, 25], [3, 5, 15, 33], [1, 11, 21, 23], [3, 7, 11, 35], [1, 13, 19, 23], [1, 15, 17, 23], [3, 5, 17, 31], [1, 13, 21, 21], [1, 15, 19, 21], [3, 5, 19, 29], [1, 17, 17, 21], [3, 5, 21, 27], [1, 17, 19, 19], [3, 5, 23, 25]]
lemma cw_56 : checkWitnessesCnt 56 witness_56 none 81 = true := by decide
lemma ineq_56 : ub12Val 56 ≤ qTree.get (56 - 2) + 81 := by decide
lemma case_56 : distinctCount 3 56 ≤ oddCount 3 56 := solve_via_ub12 (by decide) (by decide) witness_56 cw_56 ineq_56
def witness_57 : List (List ℕ) := [[1, 3, 53], [1, 5, 51], [1, 7, 49], [1, 9, 47], [3, 3, 51], [1, 11, 45], [1, 13, 43], [1, 15, 41], [1, 17, 39], [1, 19, 37], [1, 21, 35], [1, 23, 33], [1, 25, 31], [1, 27, 29], [3, 7, 47], [5, 5, 47], [3, 9, 45], [3, 11, 43], [5, 7, 45], [3, 13, 41], [3, 15, 39], [3, 17, 37], [5, 9, 43], [3, 19, 35], [3, 21, 33], [7, 7, 43], [3, 23, 31], [3, 25, 29], [3, 27, 27], [5, 11, 41], [5, 13, 39], [7, 9, 41], [5, 15, 37], [5, 17, 35], [7, 11, 39], [5, 19, 33], [9, 9, 39], [5, 21, 31], [5, 23, 29], [7, 13, 37], [5, 25, 27], [9, 11, 37], [7, 15, 35], [7, 17, 33], [9, 13, 35], [7, 19, 31], [7, 21, 29], [7, 23, 27], [7, 25, 25], [9, 15, 33], [9, 17, 31], [9, 19, 29], [9, 21, 27], [9, 23, 25]]
lemma cw_57 : checkWitnessesCnt 57 witness_57 none 54 = true := by decide
lemma ineq_57 : ub12Val 57 ≤ qTree.get (57 - 2) + 54 := by decide
lemma case_57 : distinctCount 3 57 ≤ oddCount 3 57 := solve_via_ub12 (by decide) (by decide) witness_57 cw_57 ineq_57
def witness_58 : List (List ℕ) := [[1, 3, 3, 51], [1, 3, 5, 49], [1, 3, 7, 47], [1, 5, 5, 47], [1, 3, 9, 45], [1, 3, 11, 43], [1, 5, 7, 45], [1, 3, 13, 41], [1, 3, 15, 39], [1, 5, 9, 43], [1, 7, 7, 43], [1, 3, 17, 37], [1, 5, 11, 41], [1, 3, 19, 35], [1, 3, 21, 33], [1, 7, 9, 41], [1, 5, 13, 39], [1, 3, 23, 31], [1, 3, 25, 29], [1, 5, 15, 37], [1, 7, 11, 39], [1, 3, 27, 27], [1, 9, 9, 39], [1, 5, 17, 35], [1, 7, 13, 37], [1, 5, 19, 33], [1, 9, 11, 37], [1, 5, 21, 31], [1, 7, 15, 35], [1, 5, 23, 29], [1, 9, 13, 35], [1, 7, 17, 33], [1, 5, 25, 27], [1, 7, 19, 31], [1, 9, 15, 33], [1, 7, 21, 29], [1, 9, 17, 31], [1, 7, 23, 27], [1, 7, 25, 25]]
lemma cw_58 : checkWitnessesCnt 58 witness_58 none 39 = true := by decide
lemma ineq_58 : ub12Val 58 ≤ qTree.get (58 - 2) + 39 := by decide
lemma case_58 : distinctCount 3 58 ≤ oddCount 3 58 := solve_via_ub12 (by decide) (by decide) witness_58 cw_58 ineq_58
def witness_59 : List (List ℕ) := [[1, 3, 55], [1, 5, 53], [1, 7, 51], [1, 9, 49], [1, 11, 47]]
lemma cw_59 : checkWitnessesCnt 59 witness_59 none 5 = true := by decide
lemma ineq_59 : ub12Val 59 ≤ qTree.get (59 - 2) + 5 := by decide
lemma case_59 : distinctCount 3 59 ≤ oddCount 3 59 := solve_via_ub12 (by decide) (by decide) witness_59 cw_59 ineq_59

/-- Complete proof for ALL `21 ≤ n ≤ 59`! -/
theorem main_21_59 {n : ℕ} (h1 : 21 ≤ n) (h2 : n ≤ 59) :
    distinctCount 3 n ≤ oddCount 3 n := by
  interval_cases n
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
  · exact case_51
  · exact case_52
  · exact case_53
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59

/- ============================================================================
   Section 7: Main Theorem (Ballantine–Beck–Merca 2024, Conjecture 1 (ii))
   ============================================================================ -/

end Arxiv2408Proof

/-- Proof of `Arxiv2408_13346.oddCount_three_ge_distinctCount_three`:
for all `n ≥ 21`, `distinctCount 3 n ≤ oddCount 3 n`. -/
public theorem Arxiv2408_13346.oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    Arxiv2408_13346.distinctCount 3 n ≤ Arxiv2408_13346.oddCount 3 n := by
  by_cases h59 : n ≤ 59
  · exact Arxiv2408Proof.main_21_59 hn h59
  · by_cases h462 : n ≤ 462
    · exact Arxiv2408Proof.main_60_462 (by omega) h462
    · exact Arxiv2408Proof.main_ge_463_final (by omega)

import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2
import Mathlib

/-!
# Cofactor-Digit & Prime-Density Reduction for `Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R2.H3`

We reduce the explicit carry sieve `OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2.H3` to two
cleaner, decoupled statements:

1. **Threshold normalization**: Setting `B = 4 * (k + 1) * C` and `T ≥ max (4 * M * B ^ 2) (2 * B)`
   proves `Nat.sqrt (M * T) + 1 ≤ T / B`, eliminating `Nat.sqrt (M * T)` and `T / B` in favor of a
   pure linear density `T ≤ C * G.card`.
2. **Cofactor base-`p` digit criterion & sweet-spot primes**: When `n = p * q + i` with `i < p`,
   any base-`p` digit `d = (q / p ^ r) % p` with `p ≤ 2 * d` yields a carry at `j = r + 2`,
   `p ^ (r + 2) ≤ 2 * (n % p ^ (r + 2))`. In particular, every sweet-spot prime
   `n - i < p ^ 2 ≤ 2 * (n - i)` satisfies `q < p ≤ 2 * q` and passes automatically at `r = 0`.
3. **Large-prime elimination**: By an explicit `biUnion` count, at most
   `3 * (k + 1) * ((range (M * T)).filter Nat.Prime).card` values `t < T` have some
   `M * (t + 1) - 1 - i` (`i ≤ k`) divisible by a prime `p` with `M * T < 4 * p`.

This decouples the problem into:
* `H1`: the cofactor base-`p` digit sieve on primes `B < p` with `4 * p ≤ M * T`, free of
  `Nat.sqrt`, `T / B`, and sweet-spot primes.
* `H2`: the unconditional elementary prime-density bound `A * π(X) ≤ X` for large `X`.
-/

-- Credit: @fyzmesa

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R1

open Finset
open scoped Classical

private lemma sqrt_add_one_le_div {M B T : ℕ} (hB : 1 ≤ B) (hT1 : 4 * M * B ^ 2 ≤ T)
    (hT2 : 2 * B ≤ T) : Nat.sqrt (M * T) + 1 ≤ T / B := by
  have h2B_pos : 0 < 2 * B := by omega
  have h1 : 1 ≤ T / (2 * B) := Nat.div_pos hT2 h2B_pos
  have hsq : Nat.sqrt (M * T) ≤ T / (2 * B) := by
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt']
    have hmod : T < 2 * B * (T / (2 * B) + 1) := by
      have := Nat.div_add_mod T (2 * B)
      have := Nat.mod_lt T h2B_pos
      nlinarith
    have hmul : 4 * B ^ 2 * (M * T) ≤ T * T := by nlinarith
    have hsq2 : T * T < (2 * B * (T / (2 * B) + 1)) * (2 * B * (T / (2 * B) + 1)) :=
      Nat.mul_lt_mul'' hmod hmod
    have hrew : (2 * B * (T / (2 * B) + 1)) * (2 * B * (T / (2 * B) + 1)) =
        4 * B ^ 2 * ((T / (2 * B) + 1) ^ 2) := by ring
    rw [hrew] at hsq2
    have hlt : 4 * B ^ 2 * (M * T) < 4 * B ^ 2 * ((T / (2 * B) + 1) ^ 2) :=
      lt_of_le_of_lt hmul hsq2
    exact (Nat.mul_lt_mul_left (by positivity)).mp hlt
  have h2 : 2 * (T / (2 * B)) ≤ T / B := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hdiv := Nat.div_mul_le_self T (2 * B)
    linarith
  omega

private lemma cofactor_digit_gives_carry {p n q i r : ℕ} (hp : 0 < p) (hi : i < p)
    (hn : n = p * q + i) (hdig : p ≤ 2 * ((q / p ^ r) % p)) :
    p ^ (r + 2) ≤ 2 * (n % p ^ (r + 2)) := by
  have hpr_pos : 0 < p ^ r := Nat.pow_pos hp
  have hpr1_pos : 0 < p ^ (r + 1) := Nat.pow_pos hp
  have hmod_lt : p * (q % p ^ (r + 1)) + i < p ^ (r + 2) := by
    have hqlt : q % p ^ (r + 1) < p ^ (r + 1) := Nat.mod_lt q hpr1_pos
    have hpow : p ^ (r + 2) = p * p ^ (r + 1) := by ring
    rw [hpow]
    nlinarith
  have hn_mod : n % p ^ (r + 2) = p * (q % p ^ (r + 1)) + i := by
    have hq_eq : q = p ^ (r + 1) * (q / p ^ (r + 1)) + q % p ^ (r + 1) :=
      (Nat.div_add_mod q (p ^ (r + 1))).symm
    have hrew : n = p ^ (r + 2) * (q / p ^ (r + 1)) + (p * (q % p ^ (r + 1)) + i) := by
      conv_lhs => rw [hn, hq_eq]
      ring
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
  have hdiv_mod : (q % p ^ (r + 1)) / p ^ r = (q / p ^ r) % p := by
    have hq_eq : q = p ^ (r + 1) * (q / p ^ (r + 1)) + q % p ^ (r + 1) :=
      (Nat.div_add_mod q (p ^ (r + 1))).symm
    have hstep : q / p ^ r = p * (q / p ^ (r + 1)) + (q % p ^ (r + 1)) / p ^ r := by
      have hpow : p ^ (r + 1) = p ^ r * p := by ring
      calc q / p ^ r
          = (p ^ r * (p * (q / p ^ (r + 1))) + q % p ^ (r + 1)) / p ^ r := by
              congr 1
              conv_lhs => rw [hq_eq, hpow]
              ring
        _ = p * (q / p ^ (r + 1)) + (q % p ^ (r + 1)) / p ^ r :=
              Nat.mul_add_div hpr_pos _ _
    have hlt_p : (q % p ^ (r + 1)) / p ^ r < p := by
      rw [Nat.div_lt_iff_lt_mul hpr_pos]
      have hpow : p * p ^ r = p ^ (r + 1) := by ring
      rw [hpow]
      exact Nat.mod_lt q hpr1_pos
    rw [hstep, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_p]
  have hq_ge : p ^ r * ((q / p ^ r) % p) ≤ q % p ^ (r + 1) := by
    rw [← hdiv_mod]
    exact Nat.mul_div_le (q % p ^ (r + 1)) (p ^ r)
  have hpow2 : p ^ (r + 2) = p * p ^ r * p := by ring
  calc p ^ (r + 2)
      = p * p ^ r * p := hpow2
    _ ≤ p * p ^ r * (2 * ((q / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
    _ = 2 * p * (p ^ r * ((q / p ^ r) % p)) := by ring
    _ ≤ 2 * p * (q % p ^ (r + 1)) := Nat.mul_le_mul_left _ hq_ge
    _ ≤ 2 * (p * (q % p ^ (r + 1)) + i) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
    _ = 2 * (n % p ^ (r + 2)) := by rw [hn_mod]

private lemma bad_large_prime_card_le {k M T : ℕ} (hM : k + 1 < M) :
    ((range T).filter (fun t =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < 4 * p ∧ p ∣ M * (t + 1) - 1 - i)).card ≤
    3 * (k + 1) * ((range (M * T)).filter Nat.Prime).card := by
  let Bad := (range T).filter (fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < 4 * p ∧ p ∣ M * (t + 1) - 1 - i)
  let Pr := (range (M * T)).filter Nat.Prime
  have hsub : Bad ⊆ Pr.biUnion (fun p => (Icc 1 3).biUnion
      (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))) := by
    intro t ht
    simp only [Bad, mem_filter, mem_range] at ht
    rcases ht with ⟨htT, i, hik, p, hp, h4p, hpdvd⟩
    obtain ⟨q, hq⟩ := hpdvd
    have hMpos : 0 < M := by omega
    have hMT_ge : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hMt1 : k + 2 ≤ M * (t + 1) := by nlinarith
    have hpos : 0 < M * (t + 1) - 1 - i := by omega
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hq3 : q ≤ 3 := by
      have hlt : p * q < 4 * p := by omega
      have hlt' : p * q < p * 4 := by rwa [Nat.mul_comm 4 p] at hlt
      have := (Nat.mul_lt_mul_left hp.pos).mp hlt'
      omega
    have hpMT : p < M * T := by
      have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
      omega
    have heq_t : (p * q + 1 + i) / M - 1 = t := by
      have heq : p * q + 1 + i = M * (t + 1) := by omega
      rw [heq, Nat.mul_div_cancel_left (t + 1) hMpos]
      omega
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr hpMT, hp⟩, ?_⟩
    refine mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq1, hq3⟩, ?_⟩
    exact mem_image.mpr ⟨i, mem_range.mpr (by omega), heq_t⟩
  have hcard1 : Bad.card ≤ (Pr.biUnion (fun p => (Icc 1 3).biUnion
      (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1)))).card :=
    card_le_card hsub
  have hcard2 : (Pr.biUnion (fun p => (Icc 1 3).biUnion
      (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1)))).card ≤
      ∑ p ∈ Pr, ∑ q ∈ Icc 1 3, (k + 1) := by
    calc _ ≤ ∑ p ∈ Pr, ((Icc 1 3).biUnion
            (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))).card :=
          card_biUnion_le
      _ ≤ ∑ p ∈ Pr, ∑ q ∈ Icc 1 3,
            ((range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1)).card := by
          refine sum_le_sum (fun p _ => card_biUnion_le)
      _ ≤ ∑ p ∈ Pr, ∑ q ∈ Icc 1 3, (k + 1) := by
          refine sum_le_sum (fun p _ => sum_le_sum (fun q _ => ?_))
          exact card_image_le.trans (by simp)
  have hsum : (∑ _p ∈ Pr, ∑ _q ∈ Icc 1 3, (k + 1)) = 3 * (k + 1) * Pr.card := by
    simp [Nat.card_Icc]
    ring
  exact hcard1.trans (hcard2.trans (le_of_eq hsum))

/-- Cofactor base-`p` digit sieve on primes `B < p` with `4 * p ≤ M * T`, with linear density. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 1 ≤ C ∧ ∀ B : ℕ, 2 * k + 2 ≤ B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T₀ : ℕ, ∃ T : ℕ, T₀ ≤ T ∧ ∃ G : Finset ℕ, G ⊆ range T ∧
      T ≤ C * G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → 4 * p ≤ M * T → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i) ∧
        (p ^ 2 ≤ M * (t + 1) - 1 - i →
          ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p / p ^ r) % p))

/-- Elementary prime-counting density bound (`π(X) = o(X)`). -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    A * ((range X).filter Nat.Prime).card ≤ X

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 k
  obtain ⟨C, hC, hcore⟩ := h1 k
  let B : ℕ := 4 * (k + 1) * C
  have hBk : 2 * k + 2 ≤ B := by dsimp [B]; nlinarith
  refine ⟨B, hBk, fun M hkM hsmooth => ?_⟩
  obtain ⟨X₀, hX₀⟩ := h2 (12 * (k + 1) * C * M)
  let T₀ : ℕ := max (max (4 * M * B ^ 2) (2 * B)) (max X₀ (4 * C + 1))
  obtain ⟨T, hT0, G₀, hG₀T, hG₀card, hG₀good⟩ := hcore B hBk M hkM hsmooth T₀
  have hT_sq : 4 * M * B ^ 2 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT0
  have hT_2B : 2 * B ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT0
  have hT_X₀ : X₀ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT0
  have hT_pos : 4 * C + 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT0
  let Bad := (range T).filter (fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < 4 * p ∧ p ∣ M * (t + 1) - 1 - i)
  let G := G₀ \ Bad
  refine ⟨T, G, sdiff_subset.trans hG₀T, ?_, ?_⟩
  · -- Cardinality bound: `(k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card`
    have hBad_le : Bad.card ≤ 3 * (k + 1) * ((range (M * T)).filter Nat.Prime).card :=
      bad_large_prime_card_le hkM
    have hMpos : 0 < M := by omega
    have hMT_ge : X₀ ≤ M * T := le_trans hT_X₀ (Nat.le_mul_of_pos_left T hMpos)
    have hpi : 12 * (k + 1) * C * M * ((range (M * T)).filter Nat.Prime).card ≤ M * T :=
      hX₀ (M * T) hMT_ge
    have hpi' : 12 * (k + 1) * C * ((range (M * T)).filter Nat.Prime).card ≤ T := by
      have hrew : 12 * (k + 1) * C * M * ((range (M * T)).filter Nat.Prime).card =
          M * (12 * (k + 1) * C * ((range (M * T)).filter Nat.Prime).card) := by ring
      rw [hrew] at hpi
      exact Nat.le_of_mul_le_mul_left hpi hMpos
    have hBad_bound : 4 * C * Bad.card ≤ T := by
      calc 4 * C * Bad.card
          ≤ 4 * C * (3 * (k + 1) * ((range (M * T)).filter Nat.Prime).card) :=
            Nat.mul_le_mul_left _ hBad_le
        _ = 12 * (k + 1) * C * ((range (M * T)).filter Nat.Prime).card := by ring
        _ ≤ T := hpi'
    have hG_add : G₀.card ≤ G.card + Bad.card := by
      have hsub : G₀ ⊆ G ∪ Bad := by
        intro x hx
        by_cases hxb : x ∈ Bad
        · exact mem_union_right _ hxb
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩)
      exact (card_le_card hsub).trans (card_union_le G Bad)
    have h3T : 3 * T ≤ 4 * C * G.card := by nlinarith
    have hsqrt : Nat.sqrt (M * T) + 1 ≤ T / B :=
      sqrt_add_one_le_div (by omega) hT_sq hT_2B
    have h2T : 4 * C * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) ≤ 2 * T := by
      have hdiv : B * (T / B) ≤ T := Nat.mul_div_le T B
      have hstep : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ≤ 2 * (k + 1) * (T / B) := by
        nlinarith
      calc 4 * C * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1))
          ≤ 4 * C * (2 * (k + 1) * (T / B)) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (B * (T / B)) := by dsimp [B]; ring
        _ ≤ 2 * T := by omega
    have hlt : 4 * C * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < 4 * C * G.card := by
      omega
    exact (Nat.mul_lt_mul_left (by omega : 0 < 4 * C)).mp hlt
  · -- Carry condition for every `t ∈ G`, prime `p > B`, and `i ≤ k`
    intro t ht p hp hBp i hik hmod
    have htG₀ : t ∈ G₀ := (mem_sdiff.mp ht).1
    have htNotBad : t ∉ Bad := (mem_sdiff.mp ht).2
    have htT : t < T := mem_range.mp (hG₀T htG₀)
    set n : ℕ := M * (t + 1) - 1
    set m : ℕ := n - i
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hin : i ≤ n := by dsimp [n]; omega
    have hip : i < p := by omega
    have hdiv_eq : p * (n / p) = m := by
      have hda := Nat.div_add_mod n p
      dsimp [m]
      omega
    have hpdvd : p ∣ m := ⟨n / p, hdiv_eq.symm⟩
    have h4p : 4 * p ≤ M * T := by
      by_contra hgt
      apply htNotBad
      exact mem_filter.mpr ⟨mem_range.mpr htT, i, hik, p, hp, by omega, hpdvd⟩
    obtain ⟨hp2_le, hdig⟩ := hG₀good t htG₀ p hp hBp h4p i hik hpdvd
    have hq_eq : m / p = n / p := by
      rw [← hdiv_eq, Nat.mul_div_cancel_left (n / p) hp.pos]
    have hn_eq : n = p * (m / p) + i := by
      rw [hq_eq, hdiv_eq]
      exact (Nat.sub_add_cancel hin).symm
    by_cases hle : p ^ 2 ≤ m
    · obtain ⟨r, hr⟩ := hdig hle
      exact ⟨r + 2, Nat.succ_le_succ (Nat.zero_le _), cofactor_digit_gives_carry hp.pos hip hn_eq hr⟩
    · -- Sweet-spot prime: `m < p ^ 2 ≤ 2 * m` forces `m / p < p ≤ 2 * (m / p)`
      have hq_lt : m / p < p := by
        have : p * (m / p) < p * p := by rw [hq_eq, hdiv_eq]; nlinarith
        exact (Nat.mul_lt_mul_left hp.pos).mp this
      have h2q : p ≤ 2 * (m / p) := by
        have : p * p ≤ p * (2 * (m / p)) := by
          have : p * (2 * (m / p)) = 2 * (p * (m / p)) := by ring
          rw [this, hq_eq, hdiv_eq]
          nlinarith
        exact Nat.le_of_mul_le_mul_left this hp.pos
      have hr0 : p ≤ 2 * ((m / p / p ^ 0) % p) := by
        simpa [Nat.mod_eq_of_lt hq_lt] using h2q
      exact ⟨2, by decide, cofactor_digit_gives_carry hp.pos hip hn_eq hr0⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R1

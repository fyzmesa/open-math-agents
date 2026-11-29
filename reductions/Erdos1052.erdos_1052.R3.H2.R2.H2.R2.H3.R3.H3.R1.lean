import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R3.H3.R1 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R3.H3
-- Credit: @fyzmesa

/-!
# 3-adic dichotomy (`¬ 3 ∣ n` vs `3 ∣ n`) for `Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R3.H3`

We split the unitary-perfect prime-count bound by whether `3 ∣ n`, using the supplied 3-adic
valuation lower bound on `∏ p ∈ P, (1 + p ^ e p)` together with `σ*(n) = 2 * n`:
- `H1`: 3-adic parity and valuation consequences for every unitary perfect `n`:
  * when `¬ 3 ∣ n`, `Even (padicValNat 2 n)`, every simple odd prime `p ∈ S` satisfies `p % 3 = 1`,
    and every repeated odd prime `q ∈ R` with `q % 3 = 2` has `Even (n.factorization q)`.
  * when `3 ∣ n`, the count of `p ∈ S` with `p % 3 = 2`, plus `q ∈ R` with `q % 3 = 2` and odd
    exponent, plus `[Odd (padicValNat 2 n)]`, is at most `n.factorization 3`.
- `H2`: uniform prime-factor bound in the `3`-free branch `¬ 3 ∣ n` equipped with these invariants.
- `H3`: uniform prime-factor bound in the `3 ∣ n` branch equipped with the 3-adic count bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3_H3_R1

/-- 3-adic parity and valuation consequences for unitary perfect `n` from the 3-adic product bound. -/
def H1 : Prop :=
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (¬ 3 ∣ n →
      Even (padicValNat 2 n) ∧
      (∀ p ∈ S, p % 3 = 1) ∧
      (∀ q ∈ R, q % 3 = 2 → Even (n.factorization q))) ∧
    (3 ∣ n →
      (S.filter (fun p => p % 3 = 2)).card +
      (R.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card +
      (if Odd (padicValNat 2 n) then 1 else 0) ≤
        n.factorization 3)

/-- Uniform prime-factor bound for unitary perfect numbers not divisible by `3`. -/
def H2 : Prop :=
  ∃ K₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    Even (padicValNat 2 n) →
    (∀ p ∈ S, p % 3 = 1) →
    (∀ q ∈ R, q % 3 = 2 → Even (n.factorization q)) →
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    n.primeFactors.card ≤ K₁

/-- Uniform prime-factor bound for unitary perfect numbers divisible by `3`. -/
def H3 : Prop :=
  ∃ K₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (S.filter (fun p => p % 3 = 2)).card +
    (R.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card +
    (if Odd (padicValNat 2 n) then 1 else 0) ≤
      n.factorization 3 →
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      padicValNat 2 n + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    n.primeFactors.card ≤ K₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3.H3 := by
  intro h1 h2 h3 _hmod3 hval3
  obtain ⟨K₁, hK₁⟩ := h2
  obtain ⟨K₂, hK₂⟩ := h3
  refine ⟨max K₁ K₂, fun n hn hRwt hodd => ?_⟩
  obtain ⟨hnot3, hdiv3⟩ := h1 hval3 n hn
  by_cases h3n : 3 ∣ n
  · exact le_trans (hK₂ n hn h3n (hdiv3 h3n) hRwt hodd) (le_max_right K₁ K₂)
  · obtain ⟨heven2, hS1, hR2⟩ := hnot3 h3n
    exact le_trans (hK₁ n hn h3n heven2 hS1 hR2 hRwt hodd) (le_max_left K₁ K₂)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3_H3_R1

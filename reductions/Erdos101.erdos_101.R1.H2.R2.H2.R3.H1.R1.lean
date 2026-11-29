import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3
import Mathlib

-- Reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R1 of step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1
-- Credit: @fyzmesa
/-!
# Excising axis-tangent points and axis-parallel four-secants on the smooth locus

On a degree-`≤ d` plane curve `F = 0`, we split the regular-locus four-secant bound
`OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3.H1` by excising points with horizontal or vertical
tangent (`∂F/∂x = 0` or `∂F/∂y = 0`) and axis-parallel four-point lines (`x = c` or `y = c`):

* `H1` (single-coordinate irreducible Bézout bound): an irreducible polynomial
  `G : MvPolynomial (Fin 2) ℝ` with `∂G/∂x₀ ≠ 0` has at most `(deg G)^2` common real zeros
  with `∂G/∂x₀` (directly matching `Polynomial.derivative` under `finSuccEquiv ℝ 1`).
  Coordinate swap (`irreducible_pderiv_bound` via `renameEquiv ℝ (Equiv.swap 0 1)`) lifts this
  to both `k : Fin 2`, and induction on `F.totalDegree` (`axis_tangent_bound`), separating out
  axis-parallel line components where `∂Q/∂x_k = 0` (`pderiv_eq_zero_bound`, bounded by
  `4 * deg Q` via `NonCollinearFor 5`) and using regularity to rule out intersections of
  distinct or repeated factors, yields `(S.filter (∂F/∂x_k = 0)).card ≤ d^2 + 4 * d`
  for arbitrary nonzero `F` of degree `≤ d`.
* `H2` (counting on the oblique smooth-graph locus): the same `ε n²` bound for strictly oblique
  `Good` four-secants (`y = m * x + b` with `m ≠ 0`) when every `p ∈ S` satisfies `F(p) = 0`,
  `∂F/∂x(p) ≠ 0`, and `∂F/∂y(p) ≠ 0` (so `F = 0` is locally a strictly monotone smooth graph
  in both coordinates at every point of `S`), with the tangent exclusion rewritten algebraically
  as `∂F/∂x(p) + m * ∂F/∂y(p) ≠ 0` at every `p ∈ S ∩ L`.

Deleting the `≤ 2 * (d^2 + 4 * d)` axis-tangent points removes at most `2 * (d^2 + 4 * d) * n`
four-point lines by `pencil_bound`, and at most `2 * n` four-point lines are vertical or
horizontal (by `card_coord_line_le`), giving a total excision cost of at most
`(2 * (d^2 + 4 * d) + 2) * n`, which is `≤ (ε / 2) n²` for large `n`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R1

open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1
open scoped Classical Finset

/-- Every four-point line is vertical (`x = c`), horizontal (`y = c`), or the graph of a
strictly oblique affine function `y = m * x + b` with `m ≠ 0`. -/
lemma axis_or_oblique {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∃ c : ℝ, ∀ p : ℝ², p ∈ L ↔ p 0 = c) ∨
    (∃ c : ℝ, ∀ p : ℝ², p ∈ L ↔ p 1 = c) ∨
    (∃ m b : ℝ, m ≠ 0 ∧ ∀ p : ℝ², p ∈ L ↔ p 1 = m * p 0 + b) := by
  obtain ⟨b, hhoriz⟩ | ⟨m, b, hgraph⟩ := charts hL
  · exact Or.inr (Or.inl ⟨b, hhoriz⟩)
  · by_cases hm : m = 0
    · exact Or.inl ⟨b, fun p => by simpa [hm] using hgraph p⟩
    · have hinv : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
      refine Or.inr (Or.inr ⟨m⁻¹, -m⁻¹ * b, inv_ne_zero hm,
        fun p => (hgraph p).trans ⟨fun h => ?_, fun h => ?_⟩⟩)
      · linear_combination -m⁻¹ * h - p 1 * hinv
      · linear_combination -m * h + (b - p 0) * hinv

/-- Axis-parallel four-point lines (`p k = c`) have distinct `k`-th coordinates realized by
points of `S`, so there are at most `S.card` of them. -/
lemma card_coord_line_le (k : Fin 2) {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hconst : ∀ L ∈ A, ∃ c : ℝ, ∀ p : ℝ², p ∈ L ↔ p k = c) :
    A.card ≤ S.card := by
  let cs : Finset ℝ := S.image (fun p => p k)
  have h (L : A) : ∃ c ∈ cs, ∀ p : ℝ², p ∈ L.val ↔ p k = c := by
    obtain ⟨c, hc⟩ := hconst L.val L.property
    obtain ⟨⟨a, ha, b, _, _, he⟩, _⟩ := hA L.val L.property
    have haL : a ∈ L.val := he ▸ left_mem_affineSpan_pair ℝ a b
    have hac : a k = c := (hc a).mp haL
    exact ⟨c, Finset.mem_image.mpr ⟨a, ha, hac⟩, hc⟩
  choose c hc hdesc using h
  let enc (L : A) : cs := ⟨c L, hc L⟩
  have hinj : Function.Injective enc := by
    intro L M he
    have hcode : c L = c M := congrArg Subtype.val he
    exact Subtype.ext (SetLike.ext fun p =>
      (hdesc L p).trans (hcode ▸ (hdesc M p).symm))
  have hcount : A.card ≤ cs.card := by simpa using Fintype.card_le_of_injective enc hinj
  exact hcount.trans Finset.card_image_le

/-- If a non-vertical line `y = m * x + b` passes through a point `p` with `∂F/∂y(p) ≠ 0`
and is not the tangent line to `F = 0` at `p`, then the directional derivative
`∂F/∂x(p) + m * ∂F/∂y(p)` along the line is nonzero. -/
lemma non_tangent_deriv_ne_zero {F : MvPolynomial (Fin 2) ℝ} {L : AffineSubspace ℝ ℝ²}
    {m b : ℝ} {p : ℝ²}
    (hL : ∀ q : ℝ², q ∈ L ↔ q 1 = m * q 0 + b)
    (hpL : p ∈ L)
    (hdy : eval (fun i => p i) (pderiv 1 F) ≠ 0)
    (hnt : L ≠ AffineSubspace.mk' p
      ((eval (fun i => p i) (pderiv 0 F) • (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0 : ℝ² →ₗ[ℝ] ℝ) +
        eval (fun i => p i) (pderiv 1 F) • (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1 : ℝ² →ₗ[ℝ] ℝ)).ker)) :
    eval (fun i => p i) (pderiv 0 F) + m * eval (fun i => p i) (pderiv 1 F) ≠ 0 := by
  intro hzero
  apply hnt
  have hp1 : p 1 = m * p 0 + b := (hL p).mp hpL
  have hfx : eval (fun i => p i) (pderiv 0 F) = -m * eval (fun i => p i) (pderiv 1 F) := by
    linarith
  apply SetLike.ext
  intro q
  simp only [hL q, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
    LinearMap.add_apply, LinearMap.smul_apply, PiLp.projₗ_apply, PiLp.sub_apply, smul_eq_mul]
  rw [hfx]
  have hfac :
      -m * eval (fun i => p i) (pderiv 1 F) * (q 0 - p 0) +
        eval (fun i => p i) (pderiv 1 F) * (q 1 - p 1) =
      eval (fun i => p i) (pderiv 1 F) * (q 1 - (m * q 0 + b)) := by
    linear_combination -eval (fun i => p i) (pderiv 1 F) * hp1
  rw [hfac, mul_eq_zero]
  constructor
  · intro hq
    exact Or.inr (sub_eq_zero.mpr hq)
  · rintro (h | h)
    · exact absurd h hdy
    · exact sub_eq_zero.mp h

/-- Under `NonCollinearFor 5`, any axis-parallel line `p j = c` contains at most `4` points
of `S`. -/
lemma coord_fiber_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (j : Fin 2) (c : ℝ) :
    (S.filter (fun p => p j = c)).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (S.filter (fun p => p j = c)).card := by omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq h5
  have hWS : (W : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx => (Finset.mem_filter.mp (hWsub hx)).1
  have hWj : ∀ x ∈ W, x j = c := fun x hx => (Finset.mem_filter.mp (hWsub hx)).2
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  let k : Fin 2 := if j = 0 then 1 else 0
  have hWcol : Collinear ℝ (W : Set ℝ²) := by
    rw [collinear_iff_of_mem (show p₀ ∈ (W : Set ℝ²) from hp₀)]
    refine ⟨EuclideanSpace.single k 1, fun x hx => ⟨x k - p₀ k, ?_⟩⟩
    have hxj : x j = c := hWj x (Finset.mem_coe.mp hx)
    have hp0j : p₀ j = c := hWj p₀ hp₀
    ext i
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;> fin_cases i <;> simp [k] at hxj hp0j ⊢ <;> linarith
  exact hnc (W : Set ℝ²) hWS W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hWcard) hWcol

/-- If `∂F/∂x_k = 0` identically for `F : MvPolynomial (Fin 2) ℝ`, then every monomial in
`F.support` has exponent `0` in variable `k`. -/
lemma pderiv_eq_zero_support {F : MvPolynomial (Fin 2) ℝ} {k : Fin 2}
    (hpderiv : pderiv k F = 0) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) :
    m k = 0 := by
  by_contra hmk
  have hcoeff0 : (pderiv k F).coeff (m - Finsupp.single k 1) = 0 := by
    rw [hpderiv, coeff_zero]
  have hcoeff_eq : (pderiv k F).coeff (m - Finsupp.single k 1) = F.coeff m * (m k : ℝ) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum, coeff_sum]
    rw [Finset.sum_eq_single m]
    · rw [pderiv_monomial, coeff_monomial, if_pos rfl]
    · intro m' _ hm'm
      rw [pderiv_monomial, coeff_monomial]
      split_ifs with heq
      · by_cases hm'k : m' k = 0
        · rw [hm'k, Nat.cast_zero, mul_zero]
        · exfalso
          apply hm'm
          ext i
          have h1 : (m' - Finsupp.single k (1 : ℕ)) i = (m - Finsupp.single k (1 : ℕ)) i :=
            congrArg (fun f : Fin 2 →₀ ℕ => f i) heq
          by_cases hik : i = k
          · subst hik
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h1
            omega
          · simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hik] using h1
      · rfl
    · intro hm'; exact (hm' hm).elim
  rw [hcoeff_eq] at hcoeff0
  have hFm0 : F.coeff m ≠ 0 := mem_support_iff.mp hm
  have hmk0 : (m k : ℝ) = 0 := (mul_eq_zero.mp hcoeff0).resolve_left hFm0
  exact hmk (Nat.cast_eq_zero.mp hmk0)

/-- If `F ≠ 0` satisfies `∂F/∂x_k = 0`, then `F` depends only on the other coordinate, so
its zero locus is a union of at most `F.totalDegree` axis-parallel lines; under
`NonCollinearFor 5`, `S` has at most `4 * F.totalDegree` points. -/
lemma pderiv_eq_zero_bound {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) {k : Fin 2} (hpderiv : pderiv k F = 0)
    (hvan : ∀ p ∈ S, eval (fun i => p i) F = 0) :
    S.card ≤ 4 * F.totalDegree := by
  let j : Fin 2 := if k = 0 then 1 else 0
  let u : Fin 2 → Polynomial ℝ := fun i => if i = j then Polynomial.X else 0
  let W : Polynomial ℝ := (eval₂Hom Polynomial.C u) F
  have hWdeg : W.natDegree ≤ F.totalDegree := by
    dsimp only [W]
    apply degree_substitution
    intro i
    dsimp only [u]
    split_ifs <;> simp
  have heval (y : Fin 2 → ℝ) : W.eval (y j) = eval y F := by
    dsimp only [W]
    rw [eval_substitution]
    conv_lhs => rw [F.as_sum]
    conv_rhs => rw [F.as_sum]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [eval_monomial, eval_monomial]
    congr 1
    refine Finsupp.prod_congr fun i hi => ?_
    have him : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hik : i ≠ k := fun h => him (h ▸ pderiv_eq_zero_support hpderiv hm)
    have hij : i = j := by
      fin_cases k <;> fin_cases i <;> simp [j] at hik ⊢
    rw [hij]
    simp [u]
  have hW : W ≠ 0 := by
    intro hW0
    apply hF
    apply MvPolynomial.funext
    intro y
    rw [← heval y, hW0, Polynomial.eval_zero, map_zero]
  let cs : Finset ℝ := S.image (fun p => p j)
  have hcs : cs ⊆ W.roots.toFinset := by
    intro c hc
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hc
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW).mpr
      ((heval (fun i => p i)).trans (hvan p hpS)))
  have hcs_card : cs.card ≤ F.totalDegree :=
    (Finset.card_le_card hcs).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' W).trans hWdeg))
  have hmaps : Set.MapsTo (fun p : ℝ² => p j) (S : Set ℝ²) (cs : Set ℝ) :=
    fun p hp => Finset.mem_image_of_mem _ hp
  calc
    S.card = ∑ c ∈ cs, (S.filter (fun p => p j = c)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _c ∈ cs, 4 := Finset.sum_le_sum fun c _ => coord_fiber_le_four hnc j c
    _ = cs.card * 4 := by simp
    _ ≤ F.totalDegree * 4 := Nat.mul_le_mul_right 4 hcs_card
    _ = 4 * F.totalDegree := Nat.mul_comm _ _

lemma irreducible_degree_pos {Q : MvPolynomial (Fin 2) ℝ} (hQ : Irreducible Q) :
    1 ≤ Q.totalDegree := by
  by_contra hlt
  have h0 : Q.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.mp h0
  have hc0 : Q.coeff 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hC
    exact hQ.ne_zero hC
  exact hQ.not_isUnit (hC.symm ▸ (isUnit_iff_ne_zero.mpr hc0).map C)

/-- Single-coordinate irreducible Bézout bound: an irreducible polynomial
`G : MvPolynomial (Fin 2) ℝ` with `∂G/∂x₀ ≠ 0` has at most `(deg G)^2` common real zeros
with `∂G/∂x₀`. -/
def H1 : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G → pderiv 0 G ≠ 0 →
    ∀ U : Finset ℝ²,
      (∀ p ∈ U, eval (fun i => p i) G = 0 ∧ eval (fun i => p i) (pderiv 0 G) = 0) →
      U.card ≤ G.totalDegree ^ 2

/-- Coordinate symmetry lifts the `x₀`-derivative Bézout bound `H1` to both coordinates
`k : Fin 2` via `MvPolynomial.renameEquiv ℝ (Equiv.swap 0 1)`. -/
lemma irreducible_pderiv_bound (h1 : H1) (k : Fin 2)
    (G : MvPolynomial (Fin 2) ℝ) (hG : Irreducible G) (hk : pderiv k G ≠ 0)
    (U : Finset ℝ²)
    (hU : ∀ p ∈ U, eval (fun i => p i) G = 0 ∧ eval (fun i => p i) (pderiv k G) = 0) :
    U.card ≤ G.totalDegree ^ 2 := by
  fin_cases k
  · exact h1 G hG hk U hU
  · let σ : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    let φ : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.renameEquiv ℝ σ
    let swapPt : ℝ² → ℝ² := fun p =>
      EuclideanSpace.single (0 : Fin 2) (p 1) + EuclideanSpace.single (1 : Fin 2) (p 0)
    have hswap_apply (p : ℝ²) (i : Fin 2) : swapPt p i = p (σ i) := by
      fin_cases i <;> simp [swapPt, σ]
    have hswap_inj : Function.Injective swapPt := by
      intro p q hpq
      ext i
      fin_cases i
      · have h := congrArg (fun r : ℝ² => r 1) hpq
        simpa [hswap_apply, σ] using h
      · have h := congrArg (fun r : ℝ² => r 0) hpq
        simpa [hswap_apply, σ] using h
    have hG' : Irreducible (φ G) := (MulEquiv.irreducible_iff φ.toMulEquiv).mpr hG
    have hpderiv : pderiv 0 (φ G) = φ (pderiv 1 G) := by
      have hd := MvPolynomial.pderiv_rename σ.injective (1 : Fin 2) G
      simpa [φ, MvPolynomial.renameEquiv_apply, σ] using hd
    have hk' : pderiv 0 (φ G) ≠ 0 := by
      rw [hpderiv]
      intro h0
      exact hk (φ.injective (h0.trans (map_zero φ).symm))
    have heval_swap (H : MvPolynomial (Fin 2) ℝ) (p : ℝ²) :
        eval (fun i => swapPt p i) (φ H) = eval (fun i => p i) H := by
      dsimp only [φ]
      rw [MvPolynomial.renameEquiv_apply, eval_rename]
      have hfn : ((fun i => swapPt p i) ∘ σ) = (fun i => p i) := by
        funext i
        rw [Function.comp_apply, hswap_apply]
        fin_cases i <;> simp [σ]
      rw [hfn]
    have hdeg : (φ G).totalDegree = G.totalDegree := by
      dsimp only [φ]
      exact totalDegree_renameEquiv σ G
    have hbound := h1 (φ G) hG' hk' (U.image swapPt) (by
      intro q hq
      obtain ⟨p, hpU, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨(heval_swap G p).trans (hU p hpU).1, ?_⟩
      rw [hpderiv]
      exact (heval_swap (pderiv 1 G) p).trans (hU p hpU).2)
    rw [Finset.card_image_of_injective U hswap_inj, hdeg] at hbound
    exact hbound

/-- Extending the irreducible Bézout bound `H1` to an arbitrary nonzero polynomial `F`:
a set `S` of regular points on `F = 0` with no five collinear has at most
`F.totalDegree ^ 2 + 4 * F.totalDegree` points where `∂F/∂x_k = 0`. -/
lemma axis_tangent_bound (h1 : H1) (k : Fin 2) :
    ∀ m : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ m →
      ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
        (∀ p ∈ S, eval (fun i => p i) F = 0 ∧
          (eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0)) →
        (S.filter (fun p => eval (fun i => p i) (pderiv k F) = 0)).card ≤
          F.totalDegree ^ 2 + 4 * F.totalDegree := by
  intro m
  induction m with
  | zero =>
    intro F hF hdeg S _ hp
    have h0 : F.totalDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hC := totalDegree_eq_zero_iff_eq_C.mp h0
    have hc0 : F.coeff 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hC
      exact hF hC
    have hempty : (S.filter (fun p => eval (fun i => p i) (pderiv k F) = 0)).card = 0 := by
      rw [Finset.card_eq_zero]
      by_contra hne
      obtain ⟨p, hp'⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hFp := (hp p (Finset.mem_filter.mp hp').1).1
      rw [hC, eval_C] at hFp
      exact hc0 hFp
    omega
  | succ m ih =>
    intro F hF hdeg S hnc hp
    by_cases hu : IsUnit F
    · have hempty : (S.filter (fun p => eval (fun i => p i) (pderiv k F) = 0)).card = 0 := by
        rw [Finset.card_eq_zero]
        by_contra hne
        obtain ⟨p, hp'⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact (hu.map (eval (fun i => p i))).ne_zero (hp p (Finset.mem_filter.mp hp').1).1
      omega
    · obtain ⟨Q, hQirr, hQdvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hF
      obtain ⟨R, hFR⟩ := hQdvd
      have hQ0 : Q ≠ 0 := hQirr.ne_zero
      have hR0 : R ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hFR
        exact hF hFR
      have hQdeg : 1 ≤ Q.totalDegree := irreducible_degree_pos hQirr
      have hdeg_eq : F.totalDegree = Q.totalDegree + R.totalDegree := by
        rw [hFR]
        exact totalDegree_mul_of_isDomain hQ0 hR0
      have hRdeg : R.totalDegree ≤ m := by omega
      have hleib (i : Fin 2) (p : ℝ²) :
          eval (fun t => p t) (pderiv i F) =
            eval (fun t => p t) Q * eval (fun t => p t) (pderiv i R) +
            eval (fun t => p t) R * eval (fun t => p t) (pderiv i Q) := by
        rw [hFR]
        simp only [pderiv_mul, map_add, map_mul]
        ring
      let SQ : Finset ℝ² := S.filter (fun p => eval (fun i => p i) Q = 0)
      let SR : Finset ℝ² := S.filter (fun p => eval (fun i => p i) R = 0)
      have hSQsub : SQ ⊆ S := Finset.filter_subset _ _
      have hSRsub : SR ⊆ S := Finset.filter_subset _ _
      have hnotboth (p : ℝ²) (hpS : p ∈ S) :
          ¬ (eval (fun i => p i) Q = 0 ∧ eval (fun i => p i) R = 0) := by
        rintro ⟨hQp, hRp⟩
        have h0 : eval (fun i => p i) (pderiv 0 F) = 0 := by rw [hleib 0 p, hQp, hRp]; ring
        have h1' : eval (fun i => p i) (pderiv 1 F) = 0 := by rw [hleib 1 p, hQp, hRp]; ring
        rcases (hp p hpS).2 with h | h
        · exact h h0
        · exact h h1'
      have hcov :
          S.filter (fun p => eval (fun i => p i) (pderiv k F) = 0) ⊆
            SQ.filter (fun p => eval (fun i => p i) (pderiv k Q) = 0) ∪
            SR.filter (fun p => eval (fun i => p i) (pderiv k R) = 0) := by
        intro p hpF
        obtain ⟨hpS, hFk⟩ := Finset.mem_filter.mp hpF
        have hmul0 : eval (fun i => p i) Q * eval (fun i => p i) R = 0 := by
          have := (hp p hpS).1
          rw [hFR, map_mul] at this
          exact this
        rcases mul_eq_zero.mp hmul0 with hQp | hRp
        · have hRne : eval (fun i => p i) R ≠ 0 := fun h => hnotboth p hpS ⟨hQp, h⟩
          have hQk : eval (fun i => p i) (pderiv k Q) = 0 := by
            have hk' := hleib k p
            rw [hFk, hQp, zero_mul, zero_add] at hk'
            exact (mul_eq_zero.mp hk'.symm).resolve_left hRne
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpS, hQp⟩, hQk⟩)
        · have hQne : eval (fun i => p i) Q ≠ 0 := fun h => hnotboth p hpS ⟨h, hRp⟩
          have hRk : eval (fun i => p i) (pderiv k R) = 0 := by
            have hk' := hleib k p
            rw [hFk, hRp, zero_mul, add_zero] at hk'
            exact (mul_eq_zero.mp hk'.symm).resolve_left hQne
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpS, hRp⟩, hRk⟩)
      have hQbound :
          (SQ.filter (fun p => eval (fun i => p i) (pderiv k Q) = 0)).card ≤
            Q.totalDegree ^ 2 + 4 * Q.totalDegree := by
        by_cases hQk0 : pderiv k Q = 0
        · have hsub := Finset.card_le_card (Finset.filter_subset
            (fun p => eval (fun i => p i) (pderiv k Q) = 0) SQ)
          have h4 : SQ.card ≤ 4 * Q.totalDegree := pderiv_eq_zero_bound
            (hnc.subset (by exact_mod_cast hSQsub))
            hQ0 hQk0 (fun p hpQ => (Finset.mem_filter.mp hpQ).2)
          exact (hsub.trans h4).trans (Nat.le_add_left _ _)
        · have hbez := irreducible_pderiv_bound h1 k Q hQirr hQk0
            (SQ.filter (fun p => eval (fun i => p i) (pderiv k Q) = 0))
            (fun p hp' =>
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2,
               (Finset.mem_filter.mp hp').2⟩)
          omega
      have hRbound :
          (SR.filter (fun p => eval (fun i => p i) (pderiv k R) = 0)).card ≤
            R.totalDegree ^ 2 + 4 * R.totalDegree := by
        apply ih R hR0 hRdeg SR (hnc.subset (by exact_mod_cast hSRsub))
        intro p hpR
        obtain ⟨hpS, hRp⟩ := Finset.mem_filter.mp hpR
        refine ⟨hRp, ?_⟩
        rcases (hp p hpS).2 with h0 | h1'
        · left
          intro hR0'
          apply h0
          rw [hleib 0 p, hRp, hR0']
          ring
        · right
          intro hR1'
          apply h1'
          rw [hleib 1 p, hRp, hR1']
          ring
      have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have hquad :
          (Q.totalDegree + R.totalDegree) ^ 2 + 4 * (Q.totalDegree + R.totalDegree) =
            Q.totalDegree ^ 2 + 4 * Q.totalDegree + (R.totalDegree ^ 2 + 4 * R.totalDegree) +
              2 * Q.totalDegree * R.totalDegree := by
        ring
      rw [hdeg_eq]
      omega

/-- Oblique smooth-graph counting: the `ε n²` four-secant bound when every point of `S`
has `∂F/∂x ≠ 0` and `∂F/∂y ≠ 0`, and every line in `A` is a strictly oblique graph
`y = m * x + b` (`m ≠ 0`) transverse to `F = 0` at all its points in `S`
(i.e. `∂F/∂x(p) + m * ∂F/∂y(p) ≠ 0`). -/
def H2 : Prop :=
  let Good := fun (S : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (L : AffineSubspace ℝ ℝ²) =>
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
      ∃ m b : ℝ, m ≠ 0 ∧ (∀ p : ℝ², p ∈ L ↔ p 1 = m * p 0 + b) ∧
        ∀ p ∈ S, p ∈ L → eval (fun i => p i) (pderiv 0 F) + m * eval (fun i => p i) (pderiv 1 F) ≠ 0
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0 ∧
          eval (fun i => p i) (pderiv 0 F) ≠ 0 ∧ eval (fun i => p i) (pderiv 1 F) ≠ 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, Good S F L) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3.H1 := by
  intro h1 h2 d ε hε
  obtain ⟨N₂, hN₂⟩ := h2 d (ε / 2) (by positivity)
  let B : ℕ := 2 * (d ^ 2 + 4 * d) + 2
  refine ⟨max N₂ (⌈2 * (B : ℝ) / ε⌉₊ + 1), ?_⟩
  intro n hn S hS hnc F hF hdeg4 hdegd hp A hA
  have hn2 : N₂ ≤ n := (le_max_left _ _).trans hn
  have hnB : ⌈2 * (B : ℝ) / ε⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  let T : Finset ℝ² := S.filter (fun p =>
    eval (fun i => p i) (pderiv 0 F) ≠ 0 ∧ eval (fun i => p i) (pderiv 1 F) ≠ 0)
  let V₀ : Finset ℝ² := S.filter (fun p => eval (fun i => p i) (pderiv 0 F) = 0)
  let V₁ : Finset ℝ² := S.filter (fun p => eval (fun i => p i) (pderiv 1 F) = 0)
  let V : Finset ℝ² := V₀ ∪ V₁
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hV0 : V₀.card ≤ d ^ 2 + 4 * d := by
    have h := axis_tangent_bound h1 0 d F hF hdegd S hnc hp
    have hsq : F.totalDegree ^ 2 ≤ d ^ 2 := by
      simpa only [sq] using Nat.mul_le_mul hdegd hdegd
    dsimp only [V₀]
    omega
  have hV1 : V₁.card ≤ d ^ 2 + 4 * d := by
    have h := axis_tangent_bound h1 1 d F hF hdegd S hnc hp
    have hsq : F.totalDegree ^ 2 ≤ d ^ 2 := by
      simpa only [sq] using Nat.mul_le_mul hdegd hdegd
    dsimp only [V₁]
    omega
  have hV : V.card ≤ 2 * (d ^ 2 + 4 * d) := by
    have hu := Finset.card_union_le V₀ V₁
    dsimp only [V]
    omega
  let Avert : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter (fun L => ∃ c : ℝ, ∀ p : ℝ², p ∈ L ↔ p 0 = c)
  let Ahoriz : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter (fun L => ∃ c : ℝ, ∀ p : ℝ², p ∈ L ↔ p 1 = c)
  let Agood : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter (fun L => (∀ p ∈ S, p ∈ L → p ∈ T) ∧
      ∃ m b : ℝ, m ≠ 0 ∧ ∀ p : ℝ², p ∈ L ↔ p 1 = m * p 0 + b)
  let through : ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun p => A.filter (fun L => p ∈ L)
  have hcover : A ⊆ ((Agood ∪ Avert) ∪ Ahoriz) ∪ V.biUnion through := by
    intro L hL
    by_cases hkeep : ∀ p ∈ S, p ∈ L → p ∈ T
    · obtain hvert | hhoriz | hoblique := axis_or_oblique (hA L hL).1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hvert⟩)))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hhoriz⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hkeep, hoblique⟩)))
    · push Not at hkeep
      obtain ⟨p, hpS, hpL, hpnotT⟩ := hkeep
      have hpV : p ∈ V := by
        by_cases hx : eval (fun i => p i) (pderiv 0 F) = 0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hx⟩)
        · by_cases hy : eval (fun i => p i) (pderiv 1 F) = 0
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, hy⟩)
          · exact absurd (Finset.mem_filter.mpr ⟨hpS, hx, hy⟩) hpnotT
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, hpV, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩)
  have hgood : (Agood.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    apply hN₂ n hn2 T ((Finset.card_le_card hTS).trans hS)
      (hnc.subset (by exact_mod_cast hTS)) F hF hdeg4 hdegd
    · intro p hpT
      obtain ⟨hpS, hdx, hdy⟩ := Finset.mem_filter.mp hpT
      exact ⟨(hp p hpS).1, hdx, hdy⟩
    · intro L hL
      obtain ⟨hLA, hkeep, m, b, hm, hgraph⟩ := Finset.mem_filter.mp hL
      obtain ⟨hL4, hLoff, hLtan⟩ := hA L hLA
      refine ⟨mem_after_restriction hTS hL4 hkeep, hLoff, m, b, hm, hgraph, ?_⟩
      intro p hpT hpL
      exact non_tangent_deriv_ne_zero hgraph hpL (Finset.mem_filter.mp hpT).2.2
        (hLtan p (hTS hpT) (hp p (hTS hpT)).2)
  have hvert_card : Avert.card ≤ n :=
    (card_coord_line_le 0 (fun L hL => (hA L (Finset.mem_filter.mp hL).1).1)
      (fun L hL => (Finset.mem_filter.mp hL).2)).trans hS
  have hhoriz_card : Ahoriz.card ≤ n :=
    (card_coord_line_le 1 (fun L hL => (hA L (Finset.mem_filter.mp hL).1).1)
      (fun L hL => (Finset.mem_filter.mp hL).2)).trans hS
  have hbad_nat : (V.biUnion through).card ≤ (2 * (d ^ 2 + 4 * d)) * n := by
    calc
      (V.biUnion through).card ≤ ∑ p ∈ V, (through p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ V, n := Finset.sum_le_sum fun p hpV => by
        have hpS : p ∈ S := by
          rcases Finset.mem_union.mp hpV with h | h
          · exact (Finset.mem_filter.mp h).1
          · exact (Finset.mem_filter.mp h).1
        have hpencil : 3 * (through p).card ≤ S.card - 1 :=
          pencil_bound (fun L hL => (hA L hL).1) hpS
        omega
      _ = V.card * n := by simp
      _ ≤ (2 * (d ^ 2 + 4 * d)) * n := Nat.mul_le_mul_right n hV
  have hcard_union : A.card ≤ Agood.card + Avert.card + Ahoriz.card + (V.biUnion through).card := by
    have h1' := Finset.card_le_card hcover
    have h2' := Finset.card_union_le ((Agood ∪ Avert) ∪ Ahoriz) (V.biUnion through)
    have h3' := Finset.card_union_le (Agood ∪ Avert) Ahoriz
    have h4' := Finset.card_union_le Agood Avert
    omega
  have hcard_nat : A.card ≤ Agood.card + B * n := by
    have hBn : n + n + (2 * (d ^ 2 + 4 * d)) * n = B * n := by
      dsimp only [B]
      ring
    omega
  have hcard_R : (A.card : ℝ) ≤ (Agood.card : ℝ) + (B : ℝ) * (n : ℝ) := by
    exact_mod_cast hcard_nat
  have hB_le : (B : ℝ) * (n : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    have hc : 2 * (B : ℝ) / ε ≤ (⌈2 * (B : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hnB' : ((⌈2 * (B : ℝ) / ε⌉₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnB
    have h3 : 2 * (B : ℝ) / ε ≤ (n : ℝ) := by linarith
    have h4' : 2 * (B : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp h3
    have hmul := mul_le_mul_of_nonneg_right h4' (Nat.cast_nonneg n)
    nlinarith only [hmul]
  linarith [hcard_R, hgood, hB_le]

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R1

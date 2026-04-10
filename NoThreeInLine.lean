import Mathlib

/-!
# Formal Verification of Bounds for the No-Three-In-Line Problem

We establish the first formally verified bounds for the classical no-three-in-line problem
on integer grids. For any prime `p`, we prove:

- **Lower bound**: The parabolic set `{(t, t² mod p) : 0 ≤ t < p}` provides `p` points on
  the `p × p` grid with no three collinear (`parabolicSet_no_three_in_line`).
- **Upper bound**: Any no-three-in-line set on an `n × n` grid has at most `2n` points
  (`no_three_in_line_upper_bound`).

## Key Technique

The lower bound proof uses an arithmetic reduction: collinearity of three parabolic
points `(a, a² mod p)`, `(b, b² mod p)`, `(c, c² mod p)` in `ℤ²` implies that `p` divides
the Vandermonde-like product `(b-a)(c-a)(c-b)`. Since `a, b, c` are distinct elements of
`{0, ..., p-1}` and `p` is prime, each difference has absolute value in `{1, ..., p-1}`,
so none is divisible by `p`. By primality of `p`, their product is also not divisible by `p`,
yielding a contradiction.

The algebraic identity underlying the reduction is:

  `(b-a)(c²%p - a²%p) - (c-a)(b²%p - a²%p) = (b-a)(c-a)(c-b) + p·K`

for an explicit integer `K`, which follows from `x² % p = x² - p·⌊x²/p⌋`.
-/

/-! ## Definitions -/

/-- Three lattice points are collinear iff the cross product of displacement vectors vanishes,
    equivalently iff the signed area of their triangle is zero. -/
def IntCollinear (a b c : ℤ × ℤ) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)

/-- A finite set of lattice points has the no-three-in-line property if no three pairwise
    distinct members are collinear. -/
def NoThreeInLine (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → ¬IntCollinear a b c

/-- The parabolic construction for the no-three-in-line problem:
    `{(t, t² mod p) : 0 ≤ t < p}` for a natural number `p`. -/
def parabolicSet (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range p).image fun (t : ℕ) => ((t : ℤ), (t : ℤ) ^ 2 % (p : ℤ))

/-! ## Auxiliary lemmas -/

/-- Points sharing a first coordinate are automatically collinear (the displacement
    vectors both have zero first component, so their cross product vanishes). -/
lemma same_fst_collinear (x y₁ y₂ y₃ : ℤ) :
    IntCollinear (x, y₁) (x, y₂) (x, y₃) := by
  unfold IntCollinear; ring

/-- The parabolic map `t ↦ (t, t² mod p)` is injective (the first component determines `t`). -/
lemma parabolic_map_injective (p : ℕ) :
    Function.Injective (fun t : ℕ => ((t : ℤ), (t : ℤ) ^ 2 % (p : ℤ))) := by
  norm_num [Function.Injective, Int.emod_eq_of_lt]

/-! ## Properties of the parabolic set -/

/-- The parabolic set has exactly `p` elements. -/
theorem parabolicSet_card (p : ℕ) : (parabolicSet p).card = p := by
  convert Finset.card_image_of_injective _ (parabolic_map_injective p) using 1
  norm_num

/-- All points in the parabolic set lie on the grid `{0, ..., p-1}²`. -/
theorem parabolicSet_on_grid (p : ℕ) (hp : 0 < p) :
    ∀ pt ∈ parabolicSet p, 0 ≤ pt.1 ∧ pt.1 < (p : ℤ) ∧ 0 ≤ pt.2 ∧ pt.2 < (p : ℤ) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
  exact ⟨by linarith [Finset.mem_range.mp ht],
         by linarith [Finset.mem_range.mp ht],
         Int.emod_nonneg _ (by positivity),
         Int.emod_lt_of_pos _ (by positivity)⟩

/-! ## The collinearity-to-divisibility reduction -/

/-- Key algebraic identity: the cross product of three parabolic points differs from the
    Vandermonde product `(b-a)(c-a)(c-b)` by a multiple of `p`.

    Using `x² % p = x² - p·(x²/p)`, the polynomial parts cancel by the Vandermonde
    identity, leaving `p` times an explicit integer. -/
lemma cross_product_vandermonde_diff (a b c p : ℤ) :
    (p : ℤ) ∣ ((b - a) * (c ^ 2 % p - a ^ 2 % p) - (c - a) * (b ^ 2 % p - a ^ 2 % p) -
         (b - a) * (c - a) * (c - b)) := by
  rw [← Int.modEq_zero_iff_dvd]
  simp +decide [Int.ModEq, Int.sub_emod, Int.mul_emod, sq]
  simp +decide [← Int.mul_emod, - Int.sub_emod]; ring_nf; aesop

/-- If three parabolic points are collinear in `ℤ²`, then `p` divides `(b-a)(c-a)(c-b)`.

    The cross product equals `(b-a)(c-a)(c-b) + p·K` for an explicit `K`. Setting it to
    zero (collinearity) yields the divisibility. -/
theorem collinear_parabolic_dvd (a b c p : ℤ)
    (hcol : IntCollinear (a, a ^ 2 % p) (b, b ^ 2 % p) (c, c ^ 2 % p)) :
    (p : ℤ) ∣ (b - a) * (c - a) * (c - b) := by
  have h_cross : (b - a) * (c ^ 2 % p - a ^ 2 % p) - (c - a) * (b ^ 2 % p - a ^ 2 % p) =
      (b - a) * (c - a) * (c - b) +
      p * ((c - a) * (b ^ 2 / p - a ^ 2 / p) - (b - a) * (c ^ 2 / p - a ^ 2 / p)) := by
    rw [Int.emod_def, Int.emod_def, Int.emod_def]; ring
  exact ⟨-((c - a) * (b ^ 2 / p - a ^ 2 / p) - (b - a) * (c ^ 2 / p - a ^ 2 / p)),
         by linarith! [hcol.symm]⟩

/-! ## Non-divisibility from primality -/

/-- For distinct elements of `{0, ..., p-1}`, the prime `p` does not divide their difference,
    since `0 < |b - a| < p`. -/
lemma prime_not_dvd_diff (p : ℕ) (_hp : Nat.Prime p) (a b : ℤ)
    (ha : 0 ≤ a) (ha' : a < (p : ℤ)) (hb : 0 ≤ b) (hb' : b < (p : ℤ)) (hab : a ≠ b) :
    ¬(p : ℤ) ∣ (b - a) := by
  exact fun h => hab <| by obtain ⟨k, hk⟩ := h; nlinarith [show k = 0 by nlinarith]

/-- For pairwise distinct elements of `{0, ..., p-1}` with `p` prime,
    `p` does not divide `(b-a)(c-a)(c-b)`. Uses primality: if `p ∣ xyz` then `p` divides
    one of `x`, `y`, `z`, each of which is ruled out by `prime_not_dvd_diff`. -/
theorem prime_not_dvd_product (p : ℕ) (hp : Nat.Prime p) (a b c : ℤ)
    (ha : 0 ≤ a) (ha' : a < (p : ℤ)) (hb : 0 ≤ b) (hb' : b < (p : ℤ))
    (hc : 0 ≤ c) (hc' : c < (p : ℤ)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬(p : ℤ) ∣ (b - a) * (c - a) * (c - b) := by
  have h_div : (p : ℤ) ∣ (b - a) ∨ (p : ℤ) ∣ (c - a) ∨ (p : ℤ) ∣ (c - b) → False := by
    simp +zetaDelta at *
    exact ⟨fun h => hab <| by obtain ⟨k, hk⟩ := h; nlinarith [show k = 0 by nlinarith],
           fun h => hac <| by obtain ⟨k, hk⟩ := h; nlinarith [show k = 0 by nlinarith],
           fun h => hbc <| by obtain ⟨k, hk⟩ := h; nlinarith [show k = 0 by nlinarith]⟩
  haveI := Fact.mk hp; simp_all +decide [← ZMod.intCast_zmod_eq_zero_iff_dvd]

/-! ## Main theorem: the parabolic construction works -/

/-- **Main result (lower bound)**: For any prime `p`, the parabolic set
    `{(t, t² mod p) : 0 ≤ t < p}` is a no-three-in-line set of `p` points on `{0,...,p-1}²`.

    The proof combines `collinear_parabolic_dvd` (collinearity ⟹ `p ∣` product)
    with `prime_not_dvd_product` (`p ∤` product) to derive a contradiction. -/
theorem parabolicSet_no_three_in_line (p : ℕ) (hp : Nat.Prime p) :
    NoThreeInLine (parabolicSet p) := by
  intro a ha b hb c hc hab hbc hac hcol
  obtain ⟨ta, ta_range, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨tb, tb_range, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨tc, tc_range, rfl⟩ := Finset.mem_image.mp hc
  have h_div : (p : ℤ) ∣ ((tb : ℤ) - ta) * ((tc : ℤ) - ta) * ((tc : ℤ) - tb) :=
    collinear_parabolic_dvd (↑ta) (↑tb) (↑tc) (↑p) hcol
  exact absurd h_div (prime_not_dvd_product p hp ta tb tc
    (by linarith [Finset.mem_range.mp ta_range])
    (by exact_mod_cast Finset.mem_range.mp ta_range)
    (by linarith [Finset.mem_range.mp tb_range])
    (by exact_mod_cast Finset.mem_range.mp tb_range)
    (by linarith [Finset.mem_range.mp tc_range])
    (by exact_mod_cast Finset.mem_range.mp tc_range)
    (by grind +ring) (by aesop) (by aesop))

/-! ## Upper bound -/

/-- **Upper bound**: Any no-three-in-line set on `{0,...,n-1}²` has at most `2n` points.

    The proof uses the pigeonhole principle: project onto the first coordinate. Each
    column can contain at most 2 points (by `same_fst_collinear`), and there are `n`
    possible columns, giving `|S| ≤ 2n`. -/
theorem no_three_in_line_upper_bound (n : ℕ) (_hn : 0 < n)
    (S : Finset (ℤ × ℤ))
    (hgrid : ∀ pt ∈ S, 0 ≤ pt.1 ∧ pt.1 < (n : ℤ) ∧ 0 ≤ pt.2 ∧ pt.2 < (n : ℤ))
    (hntl : NoThreeInLine S) :
    S.card ≤ 2 * n := by
  have h_fibers : ∑ z ∈ Finset.image Prod.fst S,
      (S.filter (fun pt => pt.1 = z)).card = S.card := by
    grind +suggestions
  have h_fibers_card : ∀ z ∈ Finset.image Prod.fst S,
      (S.filter (fun pt => pt.1 = z)).card ≤ 2 := by
    intros z hz
    by_contra h_contra
    obtain ⟨pt₁, pt₂, pt₃, hpt₁, hpt₂, hpt₃, h_distinct⟩ :
        ∃ pt₁ pt₂ pt₃ : ℤ × ℤ, pt₁ ∈ S ∧ pt₂ ∈ S ∧ pt₃ ∈ S ∧
        pt₁.1 = z ∧ pt₂.1 = z ∧ pt₃.1 = z ∧ pt₁ ≠ pt₂ ∧ pt₂ ≠ pt₃ ∧ pt₁ ≠ pt₃ := by
      obtain ⟨s, hs⟩ := Finset.two_lt_card.mp (not_le.mp h_contra)
      grind
    exact hntl pt₁ hpt₁ pt₂ hpt₂ pt₃ hpt₃ h_distinct.2.2.2.1 h_distinct.2.2.2.2.1
      h_distinct.2.2.2.2.2 (by unfold IntCollinear; aesop)
  have h_image_card : (Finset.image Prod.fst S).card ≤ n := by
    exact le_trans (Finset.card_le_card <| Finset.image_subset_iff.mpr
      fun x hx => Finset.mem_Ico.mpr ⟨hgrid x hx |>.1, hgrid x hx |>.2.1⟩) (by simp)
  exact h_fibers ▸ le_trans (Finset.sum_le_sum h_fibers_card) (by norm_num; linarith)

/-! ## Combined result -/

/-- For any prime `p`, there exists a no-three-in-line set of size `p` on `{0,...,p-1}²`,
    and any no-three-in-line set on this grid has at most `2p` points.
    This gives formally verified bounds `p ≤ f(p) ≤ 2p` where `f(p)` is the maximum
    size of a no-three-in-line set on the `p × p` grid. -/
theorem ntil_bounds_for_prime (p : ℕ) (hp : Nat.Prime p) :
    (∃ S : Finset (ℤ × ℤ),
      (∀ pt ∈ S, 0 ≤ pt.1 ∧ pt.1 < (p : ℤ) ∧ 0 ≤ pt.2 ∧ pt.2 < (p : ℤ)) ∧
      NoThreeInLine S ∧ S.card = p) ∧
    (∀ S : Finset (ℤ × ℤ),
      (∀ pt ∈ S, 0 ≤ pt.1 ∧ pt.1 < (p : ℤ) ∧ 0 ≤ pt.2 ∧ pt.2 < (p : ℤ)) →
      NoThreeInLine S → S.card ≤ 2 * p) := by
  exact ⟨⟨parabolicSet p, parabolicSet_on_grid p hp.pos,
          parabolicSet_no_three_in_line p hp, parabolicSet_card p⟩,
         fun S hg hntl => no_three_in_line_upper_bound p hp.pos S hg hntl⟩

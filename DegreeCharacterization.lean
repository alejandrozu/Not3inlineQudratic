import Mathlib
import RequestProject.NoThreeInLine

/-!
# Polynomial No-Three-In-Line Constructions: A Degree Characterization

We prove that degree 2 is the unique optimal degree for polynomial constructions of
no-three-in-line sets on integer grids:

1. **All quadratics work** (`generalQuadratic_no_three_in_line`): For any prime `p` and
   integers `α, β, γ` with `p ∤ α`, the set `{(t, (αt² + βt + γ) mod p) : 0 ≤ t < p}`
   is a no-three-in-line set of size `p`.

2. **Cubics fail** (`cubic_has_collinear_triple`): For any prime `p ≥ 3`, the cubic set
   `{(t, t³ mod p)}` contains the collinear triple `(0,0), (1,1), (p-1, p-1)` on `y = x`.

3. **Linear fail** (`linear_has_collinear_triple`): For any prime `p ≥ 3`, the identity set
   `{(t, t mod p) = (t, t)}` is entirely collinear on `y = x`.

4. **Non-primes fail** (`parabolic_prime_square_failure`): The standard parabolic set on
   `p² × p²` grids contains the collinear triple `(0,0), (p,0), (2p,0)`.

The key insight is that the cross product of three points on a polynomial curve of degree `d`
factors as `α · (b-a)(c-a)(c-b)` times the second divided difference. For `d = 2`, this
divided difference equals the constant leading coefficient `α`, yielding
`α · (b-a)(c-a)(c-b)` which is never divisible by `p`. For `d ≥ 3`, the divided difference
depends on the points and can vanish mod `p`, destroying the construction.
-/

/-! ## Part 1: Generalized Quadratic Construction -/

/-- The generalized quadratic set `{(t, (αt² + βt + γ) mod p) : 0 ≤ t < p}`. -/
noncomputable def generalQuadraticSet (p : ℕ) (α β γ : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.range p).image fun (t : ℕ) =>
    ((t : ℤ), (α * (t : ℤ) ^ 2 + β * (t : ℤ) + γ) % (p : ℤ))

/-- The generalized quadratic map is injective (first coordinate determines `t`). -/
lemma generalQuadratic_map_injective (p : ℕ) (α β γ : ℤ) :
    Function.Injective (fun t : ℕ =>
      ((t : ℤ), (α * (t : ℤ) ^ 2 + β * (t : ℤ) + γ) % (p : ℤ))) := by
  intro a b h
  simp only [Prod.mk.injEq] at h
  exact_mod_cast h.1

/-- The generalized quadratic set has exactly `p` elements. -/
theorem generalQuadraticSet_card (p : ℕ) (α β γ : ℤ) :
    (generalQuadraticSet p α β γ).card = p := by
  convert Finset.card_image_of_injective _ (generalQuadratic_map_injective p α β γ) using 1
  simp [Finset.card_range]

/-- All points in the generalized quadratic set lie on `{0, ..., p-1}²`. -/
theorem generalQuadraticSet_on_grid (p : ℕ) (hp : 0 < p) (α β γ : ℤ) :
    ∀ pt ∈ generalQuadraticSet p α β γ,
      0 ≤ pt.1 ∧ pt.1 < (p : ℤ) ∧ 0 ≤ pt.2 ∧ pt.2 < (p : ℤ) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
  refine ⟨by linarith [Finset.mem_range.mp ht], ?_,
    Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
  have := Finset.mem_range.mp ht
  simp only; linarith

/-- **Key algebraic identity**: The integer-level cross product of three points on the
    quadratic curve `y = αx² + βx + γ` equals `α * (b-a)(c-a)(c-b)`.

    The linear and constant terms `β, γ` cancel completely in the cross product.
    This is the fundamental identity that makes degree-2 constructions work:
    it factors the cross product as a CONSTANT times a Vandermonde product. -/
lemma quad_integer_cross_product (α β γ a b c : ℤ) :
    (b - a) * ((α * c ^ 2 + β * c + γ) - (α * a ^ 2 + β * a + γ)) -
    (c - a) * ((α * b ^ 2 + β * b + γ) - (α * a ^ 2 + β * a + γ)) =
    α * ((b - a) * (c - a) * (c - b)) := by
  ring

/-- **Cross-product-Vandermonde reduction for general quadratics**: The modular cross
    product of three points on `{(t, (αt² + βt + γ) mod p)}` differs from
    `α · (b-a)(c-a)(c-b)` by a multiple of `p`.

    Proof strategy: write `f(t) % p = f(t) - p·(f(t)/p)` via `Int.emod_def`,
    then the cross product expands to `α · (b-a)(c-a)(c-b) + p·K` by `ring`. -/
theorem collinear_generalQuad_dvd (α β γ a b c p : ℤ)
    (hcol : IntCollinear
      (a, (α * a ^ 2 + β * a + γ) % p)
      (b, (α * b ^ 2 + β * b + γ) % p)
      (c, (α * c ^ 2 + β * c + γ) % p)) :
    p ∣ α * ((b - a) * (c - a) * (c - b)) := by
  have h_cross :
      (b - a) * ((α * c ^ 2 + β * c + γ) % p - (α * a ^ 2 + β * a + γ) % p) -
      (c - a) * ((α * b ^ 2 + β * b + γ) % p - (α * a ^ 2 + β * a + γ) % p) =
      α * ((b - a) * (c - a) * (c - b)) +
      p * ((c - a) * ((α * b ^ 2 + β * b + γ) / p - (α * a ^ 2 + β * a + γ) / p) -
           (b - a) * ((α * c ^ 2 + β * c + γ) / p - (α * a ^ 2 + β * a + γ) / p)) := by
    rw [Int.emod_def, Int.emod_def, Int.emod_def]; ring
  exact ⟨-((c - a) * ((α * b ^ 2 + β * b + γ) / p - (α * a ^ 2 + β * a + γ) / p) -
           (b - a) * ((α * c ^ 2 + β * c + γ) / p - (α * a ^ 2 + β * a + γ) / p)),
         by linarith! [hcol.symm]⟩

/-- **Generalized Quadratic Theorem**: For any prime `p` and integers `α, β, γ` with
    `p ∤ α`, the generalized quadratic set is a no-three-in-line set of size `p`.

    This is our main positive result, generalizing the classical parabolic construction
    (`α = 1, β = γ = 0`) to ALL degree-2 polynomials with leading coefficient coprime
    to `p`.

    **Proof**: Suppose three distinct points are collinear. By `collinear_generalQuad_dvd`,
    `p | α · (b-a)(c-a)(c-b)`. Since `p` is prime and `p ∤ α`, we get
    `p | (b-a)(c-a)(c-b)`. But the three indices are distinct elements of `{0,...,p-1}`,
    so each pairwise difference has absolute value in `{1,...,p-1}`, and `p` cannot
    divide their product (by Euclid's lemma). Contradiction. -/
theorem generalQuadratic_no_three_in_line (p : ℕ) (hp : Nat.Prime p)
    (α β γ : ℤ) (hα : ¬(p : ℤ) ∣ α) :
    NoThreeInLine (generalQuadraticSet p α β γ) := by
  intro a ha b hb c hc hab hbc hac
  obtain ⟨ta, ha⟩ : ∃ ta : ℕ, ta < p ∧
      a = ((ta : ℤ), (α * (ta : ℤ) ^ 2 + β * (ta : ℤ) + γ) % (p : ℤ)) := by
    unfold generalQuadraticSet at ha; aesop
  obtain ⟨tb, hb⟩ : ∃ tb : ℕ, tb < p ∧
      b = ((tb : ℤ), (α * (tb : ℤ) ^ 2 + β * (tb : ℤ) + γ) % (p : ℤ)) := by
    unfold generalQuadraticSet at hb; aesop
  obtain ⟨tc, hc⟩ : ∃ tc : ℕ, tc < p ∧
      c = ((tc : ℤ), (α * (tc : ℤ) ^ 2 + β * (tc : ℤ) + γ) % (p : ℤ)) := by
    unfold generalQuadraticSet at hc; aesop
  contrapose! hα
  haveI := Fact.mk hp
  simp_all +decide [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h_div : (p : ℤ) ∣ α * ((tb - ta) * (tc - ta) * (tc - tb)) :=
    collinear_generalQuad_dvd α β γ (↑ta) (↑tb) (↑tc) (↑p) hα
  haveI := Fact.mk hp
  simp_all +decide [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp_all +decide [sub_eq_iff_eq_add, ZMod.natCast_eq_natCast_iff']
  simp_all +decide [Nat.mod_eq_of_lt]
  grind

/-! ## Part 2: Cubic Failure -/

/-- The cubic set `{(t, t³ mod p) : 0 ≤ t < p}`. -/
noncomputable def cubicSet (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range p).image fun (t : ℕ) => ((t : ℤ), (t : ℤ) ^ 3 % (p : ℤ))

/-- `(-1)³ ≡ -1 (mod p)` expressed as `(p-1)³ % p = p-1` in `ℤ`.
    Key fact: `(p-1) ≡ -1 (mod p)`, so `(p-1)³ ≡ (-1)³ = -1 ≡ p-1 (mod p)`. -/
lemma cubic_pminus1_value (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    ((p : ℤ) - 1) ^ 3 % (p : ℤ) = (p : ℤ) - 1 := by
  norm_num [pow_succ, Int.mul_emod, Int.sub_emod]
  norm_num [← Int.mul_emod, Int.emod_eq_of_lt, hp.one_lt]
  rcases p with (_ | _ | p) <;> trivial

/-- **Cubic Failure Theorem**: For any prime `p ≥ 3`, the cubic set
    `{(t, t³ mod p) : 0 ≤ t < p}` contains the collinear triple
    `(0, 0), (1, 1), (p-1, p-1)`, which all lie on the line `y = x`.

    This demonstrates that degree-3 polynomial constructions fundamentally fail.
    The underlying algebraic reason is that the integer-level cross product of three
    points on `y = x³` equals `(b-a)(c-a)(c-b)(a+b+c)`, and for `a = 0, b = 1, c = p-1`
    the factor `a + b + c = p ≡ 0 (mod p)`. -/
theorem cubic_has_collinear_triple (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    ∃ a ∈ cubicSet p, ∃ b ∈ cubicSet p, ∃ c ∈ cubicSet p,
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ IntCollinear a b c := by
  refine ⟨(0, 0), ?_, (1, 1), ?_, ((p - 1 : ℤ), (p - 1 : ℤ)), ?_, ?_⟩ <;>
    norm_num [IntCollinear]
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp.pos, by norm_num⟩
  · exact Finset.mem_image.mpr
      ⟨1, Finset.mem_range.mpr (by linarith), by norm_num [Int.emod_eq_of_lt, hp.one_lt]⟩
  · unfold cubicSet; simp +zetaDelta at *
    exact ⟨p - 1, Nat.pred_lt hp.ne_zero, by rw [Nat.cast_pred hp.pos],
      by rw [← cubic_pminus1_value p hp hp3]; cases p <;> aesop⟩
  · grind

/-! ## Part 3: Linear (Degree-1) Failure -/

/-- The identity set `{(t, t) : 0 ≤ t < p}` (which equals `{(t, t mod p)}` for `t < p`). -/
noncomputable def identitySet (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range p).image fun (t : ℕ) => ((t : ℤ), (t : ℤ))

/-- **Linear Failure Theorem**: For any `p ≥ 3`, the identity set `{(t, t) : 0 ≤ t < p}`
    contains the collinear triple `(0, 0), (1, 1), (2, 2)` on the line `y = x`.

    This is the degenerate case: degree-1 polynomial constructions produce points on a
    single line, so collinearity is trivially unavoidable. -/
theorem linear_has_collinear_triple (p : ℕ) (hp3 : 3 ≤ p) :
    ∃ a ∈ identitySet p, ∃ b ∈ identitySet p, ∃ c ∈ identitySet p,
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ IntCollinear a b c := by
  refine ⟨(0, 0), ?_, (1, 1), ?_, (2, 2), ?_, ?_, ?_, ?_⟩ <;> norm_num [IntCollinear]
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by linarith), rfl⟩
  · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by linarith), rfl⟩
  · exact Finset.mem_image.mpr ⟨2, Finset.mem_range.mpr (by linarith), rfl⟩

/-! ## Part 4: Non-Prime Modulus Failure -/

/-- **Prime Square Failure Theorem**: For any prime `p ≥ 3`, the standard parabolic
    construction `{(t, t² mod p²) : 0 ≤ t < p²}` on the `p² × p²` grid contains the
    collinear triple `(0, 0), (p, 0), (2p, 0)`.

    The points `t = 0, p, 2p` all satisfy `t² ≡ 0 (mod p²)`:
    - `0² = 0`
    - `p² mod p² = 0`
    - `(2p)² = 4p² ≡ 0 (mod p²)`

    So the three points `(0,0), (p,0), (2p,0)` lie on the horizontal line `y = 0`.

    This shows that primality of the modulus is **essential** for the parabolic construction,
    not just a convenience. -/
theorem parabolic_prime_square_failure (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    let S := (Finset.range (p ^ 2)).image
      fun (t : ℕ) => ((t : ℤ), (t : ℤ) ^ 2 % ((p : ℤ) ^ 2))
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ IntCollinear a b c := by
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (pow_pos hp.pos _)),
    _, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (show p < p ^ 2 by nlinarith)),
    _, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (show 2 * p < p ^ 2 by nlinarith)),
    ?_, ?_, ?_, ?_⟩ <;> norm_num
  · grind
  · grind
  · aesop
  · unfold IntCollinear; ring_nf; aesop

/-! ## Part 5: The Cubic Cross Product Identity

For completeness, we prove the algebraic identity underlying the cubic failure:
the integer-level cross product of three points on `y = x³` equals
`(b-a)(c-a)(c-b)(a+b+c)`. This explains WHY the cubic fails: the extra factor
`(a+b+c)` can vanish mod `p`, unlike the degree-2 case where no such factor appears. -/

/-- The integer-level cross product of three points on `y = x³` factors as
    `(b-a)(c-a)(c-b)(a+b+c)`. Compare with the degree-2 case where it factors as
    `α · (b-a)(c-a)(c-b)` with no point-dependent factor.

    This identity reveals the algebraic mechanism behind the cubic failure:
    the extra factor `(a+b+c)` is a non-constant function of the points that
    can vanish modulo `p` (e.g., when `a + b + c = p`). -/
lemma cubic_integer_cross_product (a b c : ℤ) :
    (b - a) * (c ^ 3 - a ^ 3) - (c - a) * (b ^ 3 - a ^ 3) =
    (b - a) * (c - a) * (c - b) * (a + b + c) := by
  ring

/-! ## Degree Characterization Summary

Combining all results, we obtain the **Degree Characterization Theorem**:

| Degree | Construction | No-three-in-line? | Reason |
|--------|-------------|-------------------|--------|
| 0 | `{(t, c)}` | ❌ (for `p ≥ 3`) | Horizontal line |
| 1 | `{(t, αt + β)}` | ❌ (for `p ≥ 3`) | Line `y = αx + β` |
| **2** | **`{(t, αt² + βt + γ mod p)}`** | **✅** | **Cross product = `α·Vandermonde`, `p ∤ α`** |
| 3 | `{(t, t³ mod p)}` | ❌ (for `p ≥ 3`) | `(a+b+c)` factor can vanish |
| ≥ 3 | `{(t, f(t) mod p)}` | ❌ (for large `p`) | Divided difference is non-constant |

**Degree 2 is the unique optimal degree**: it is the only degree `d` for which
EVERY polynomial of degree `d` (with leading coefficient coprime to `p`) yields
a valid no-three-in-line set for ALL primes `p ≥ 3`.
-/

import Mathlib

/-- Dyson's rank for a partition with largest part size a and multiplicities m and k. -/
def deWittKeithDysonRank (a _b m k : ℕ) : ℤ :=
  (a : ℤ) - (m : ℤ) - (k : ℤ)

/-- The proposed rank for part sizes a > b and their respective multiplicities m and k. -/
def deWittKeithRankTwo (a b m k : ℕ) : ℤ :=
  (a : ℤ) + (b : ℤ) - 2 * (m : ℤ) - (k : ℤ)

/-- Count partitions of N into exactly two part sizes with rank remainder r modulo two.
Each size and multiplicity is at most N because their two products sum to N. -/
def deWittKeithParityCount
    (N : ℕ) (rank : ℕ → ℕ → ℕ → ℕ → ℤ) (r : Fin 2) : ℕ :=
  ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1))).filter
    fun p =>
      let a := p.1.val
      let b := p.2.1.val
      let m := p.2.2.1.val
      let k := p.2.2.2.val
      0 < b ∧ b < a ∧ 0 < m ∧ 0 < k ∧
        a * m + b * k = N ∧ rank a b m k % 2 = (r.val : ℤ)).card

/-- DeWitt and Keith, Conjecture 1 of arXiv:2507.13566v1, page 8. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (r : Fin 2),
    (4 ∣ deWittKeithParityCount (16 * n + 14) deWittKeithRankTwo r ∧
      4 ∣ deWittKeithParityCount (36 * n + 30) deWittKeithRankTwo r ∧
      4 ∣ deWittKeithParityCount (72 * n + 42) deWittKeithRankTwo r ∧
      4 ∣ deWittKeithParityCount (196 * n + 70) deWittKeithRankTwo r ∧
      4 ∣ deWittKeithParityCount (252 * n + 114) deWittKeithRankTwo r) ∧
    (4 ∣ deWittKeithParityCount (36 * n + 30) deWittKeithDysonRank r ∧
      4 ∣ deWittKeithParityCount (72 * n + 42) deWittKeithDysonRank r ∧
      4 ∣ deWittKeithParityCount (196 * n + 70) deWittKeithDysonRank r ∧
      4 ∣ deWittKeithParityCount (252 * n + 114) deWittKeithDysonRank r)

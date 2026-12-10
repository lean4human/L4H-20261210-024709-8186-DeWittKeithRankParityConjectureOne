-- trureturing-ref: 2882afff00aba75d4fbf75339d3ca237942c4588
import Target
import D5.S3.Combinatorics.Partitions.DeWittKeith.ConjectureOne

/-!
trureturing proves DeWitt–Keith Conjecture 1 as
`D5.S3.Combinatorics.Partitions.DeWittKeith.conjectureOne`, stated with `rankCount`, the number
of two-size partitions `(a, b, m, k)` of a given weight whose rank has a given parity. The admitted
target counts the same quadruples inside `Fin (N + 1) ^ 4`. The equivalence below identifies the
two counts; the ranks agree definitionally.
-/

theorem D5.S3.Combinatorics.Partitions.DeWittKeith.L4HBridge.quad_bounds (x : Partition) (N : ℕ) (hw : x.weight = N) :
    x.a < N + 1 ∧ x.b < N + 1 ∧ x.m < N + 1 ∧ x.k < N + 1 := by
  have hw' : x.a * x.m + x.b * x.k = N := hw
  have ha := Nat.le_mul_of_pos_right x.a x.m_pos
  have hb := Nat.le_mul_of_pos_right x.b x.k_pos
  have hm := Nat.le_mul_of_pos_left x.m (x.b_pos.trans x.size_lt)
  have hk := Nat.le_mul_of_pos_left x.k x.b_pos
  omega

/-- The four coordinates of a two-size partition of weight `N`. -/
def D5.S3.Combinatorics.Partitions.DeWittKeith.L4HBridge.toQuad {N : ℕ} (x : AtWeight N) : Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) :=
  (⟨x.val.a, (quad_bounds x.val N x.property).1⟩,
    ⟨x.val.b, (quad_bounds x.val N x.property).2.1⟩,
    ⟨x.val.m, (quad_bounds x.val N x.property).2.2.1⟩,
    ⟨x.val.k, (quad_bounds x.val N x.property).2.2.2⟩)

/-- The two-size partition with admissible coordinates. -/
def D5.S3.Combinatorics.Partitions.DeWittKeith.L4HBridge.ofQuad {N : ℕ} (p : Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1))
    (h : 0 < p.2.1.val ∧ p.2.1.val < p.1.val ∧ 0 < p.2.2.1.val ∧ 0 < p.2.2.2.val ∧
      p.1.val * p.2.2.1.val + p.2.1.val * p.2.2.2.val = N) : AtWeight N :=
  ⟨⟨p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val, h.2.1, h.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

/-- trureturing's parity class count equals the admitted count. -/
theorem D5.S3.Combinatorics.Partitions.DeWittKeith.L4HBridge.rankCount_eq (N : ℕ) (rank : Partition → ℤ) (rank' : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hrank : ∀ x : Partition, rank x = rank' x.a x.b x.m x.k) (r : Fin 2) :
    rankCount N rank r = deWittKeithParityCount N rank' r := by
  unfold rankCount deWittKeithParityCount
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x => ⟨toQuad x.1, ?mem⟩
      invFun := fun p => ⟨ofQuad p.1 ?good, ?rk⟩
      left_inv := ?li
      right_inv := ?ri }
  case mem =>
    obtain ⟨⟨x, hw⟩, hr⟩ := x
    have hw' : x.a * x.m + x.b * x.k = N := hw
    have h2 : rank' x.a x.b x.m x.k % 2 = (r.val : ℤ) := by
      rw [← hrank x]
      exact hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, toQuad]
    exact ⟨x.b_pos, x.size_lt, x.m_pos, x.k_pos, hw', h2⟩
  case good =>
    have hp := p.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  case rk =>
    have hp := p.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hrank]
    exact hp.2.2.2.2.2
  case li =>
    intro x
    first
      | rfl
      | (apply Subtype.ext; apply Subtype.ext; exact Partition.ext rfl rfl rfl rfl)
  case ri =>
    intro p
    first
      | rfl
      | (apply Subtype.ext; simp [toQuad, ofQuad])

open D5.S3.Combinatorics.Partitions.DeWittKeith in
theorem wishpool_solution : wishpool_target_prop := by
  intro n r
  have hc : ConjectureOne := conjectureOne
  have h2 : ∀ p : Progression, rankCount (p.weight n) Partition.rankTwo r =
      deWittKeithParityCount (p.weight n) deWittKeithRankTwo r :=
    fun p => L4HBridge.rankCount_eq _ Partition.rankTwo deWittKeithRankTwo (fun _ => rfl) r
  have hd : ∀ p : Progression, rankCount (p.weight n) Partition.dyson r =
      deWittKeithParityCount (p.weight n) deWittKeithDysonRank r :=
    fun p => L4HBridge.rankCount_eq _ Partition.dyson deWittKeithDysonRank (fun _ => rfl) r
  have T : ∀ p : Progression,
      4 ∣ deWittKeithParityCount (p.weight n) deWittKeithRankTwo r := fun p => by
    rw [← h2 p]
    exact Nat.dvd_of_mod_eq_zero (hc p n r).1
  have D : ∀ p : Progression, p ≠ .mod16 →
      4 ∣ deWittKeithParityCount (p.weight n) deWittKeithDysonRank r := fun p hp => by
    rw [← hd p]
    exact Nat.dvd_of_mod_eq_zero ((hc p n r).2 hp)
  exact ⟨⟨T .mod16, T .mod36, T .mod72, T .mod196, T .mod252⟩,
    ⟨D .mod36 (by decide), D .mod72 (by decide), D .mod196 (by decide), D .mod252 (by decide)⟩⟩

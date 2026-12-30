import Mathlib

/-!
Counting statements behind the bounds for the perfect capacity (Theorems C and D of the paper).

The perfect capacity itself is not defined here. The file has the arithmetic that turns the upper
bound `floor(C(d,b) / C(d-a,b))` into `1` for a deck of more than `2ab` cards, and the count of the
blocks of a packing and of a Steiner system.
-/

open Finset

namespace PerfectBounds

/-! ## The upper bound is 1 for a deck of more than `2ab` cards -/

/-- A set of `b + 1` cards avoids a given set of `a` cards, or it contains one of them. -/
theorem choose_le_add_mul (d b a : ℕ) (ha : a ≤ d) :
    d.choose (b + 1) ≤ (d - a).choose (b + 1) + a * (d - 1).choose b := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := ih (by omega)
    have e : d - a = (d - (a + 1)) + 1 := by omega
    have h1 : (d - a).choose (b + 1) =
        (d - (a + 1)).choose b + (d - (a + 1)).choose (b + 1) := by
      rw [e, Nat.choose_succ_succ]
    have h2 : (d - (a + 1)).choose b ≤ (d - 1).choose b := Nat.choose_le_choose b (by omega)
    have h3 : (a + 1) * (d - 1).choose b = a * (d - 1).choose b + (d - 1).choose b := by ring
    rw [h1] at h
    rw [h3]
    omega

/-- For `d > 2ab` more than half of the sets of `b` cards avoid a given set of `a` cards. -/
theorem choose_lt_two_mul {a b d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 2 * a * b < d) :
    d.choose b < 2 * (d - a).choose b := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hab : b + 1 ≤ a * (b + 1) := Nat.le_mul_of_pos_left _ ha
  have hab' : a ≤ a * (b + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hd' : 2 * (a * (b + 1)) < d := by rw [← Nat.mul_assoc]; exact hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h1 := choose_le_add_mul (n + 1) b a (by omega)
  rw [Nat.add_sub_cancel] at h1
  have h2 : (n + 1) * n.choose b = (n + 1).choose (b + 1) * (b + 1) :=
    Nat.add_one_mul_choose_eq n b
  have hpos : 0 < (n + 1).choose (b + 1) := Nat.choose_pos (by omega)
  by_contra hcon
  have h3 : (n + 1).choose (b + 1) ≤ 2 * (a * n.choose b) := by omega
  have h4 : (n + 1) * (n + 1).choose (b + 1) ≤
      2 * (a * (b + 1)) * (n + 1).choose (b + 1) := by
    calc (n + 1) * (n + 1).choose (b + 1) ≤ (n + 1) * (2 * (a * n.choose b)) :=
          Nat.mul_le_mul_left _ h3
      _ = 2 * a * ((n + 1) * n.choose b) := by ring
      _ = 2 * (a * (b + 1)) * (n + 1).choose (b + 1) := by rw [h2]; ring
  have h5 : 2 * (a * (b + 1)) * (n + 1).choose (b + 1) <
      (n + 1) * (n + 1).choose (b + 1) := Nat.mul_lt_mul_of_pos_right hd' hpos
  exact absurd h4 (not_le.2 h5)

/-- The upper bound of Theorem D is `1` for a deck of more than `2ab` cards. -/
theorem choose_div_eq_one {a b d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 2 * a * b < d) :
    d.choose b / (d - a).choose b = 1 := by
  have h1 := choose_lt_two_mul ha hb hd
  have h2 : (d - a).choose b ≤ d.choose b := Nat.choose_le_choose b (Nat.sub_le d a)
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- A deck of more than `2ab` cards has a card left over. -/
theorem add_lt_of_two_mul_lt {a b d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 2 * a * b < d) :
    a + b + 1 ≤ d := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  nlinarith [Nat.zero_le (a * b)]

theorem add_le_choose {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ (a + b).choose a := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  clear ha
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : (a + 1 + 1 + b).choose (a + 1 + 1) =
        (a + 1 + b).choose (a + 1) + (a + 1 + b).choose (a + 1 + 1) := by
      rw [show a + 1 + 1 + b = (a + 1 + b) + 1 by omega, Nat.choose_succ_succ]
    have h2 : 0 < (a + 1 + b).choose (a + 1 + 1) := Nat.choose_pos (by omega)
    omega

/-- The weak capacity `C(a+b,a) - min(a,b)` of Theorem A is at least `max(a,b)`. -/
theorem max_le_choose_sub_min {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    max a b ≤ (a + b).choose a - min a b := by
  have h := add_le_choose ha hb
  rcases le_total a b with h' | h'
  · rw [max_eq_right h', min_eq_left h']; omega
  · rw [max_eq_left h', min_eq_right h']; omega

/-! ## Packings and Steiner systems -/

section Packing

variable {κ : Type*} [DecidableEq κ]

/-- In a family of sets no two of which have `b` common points, a set of `b` points lies in at
most one member. -/
theorem block_unique {b : ℕ} {Φ : Finset (Finset κ)}
    (hΦ : ∀ F ∈ Φ, ∀ F' ∈ Φ, F ≠ F' → (F ∩ F').card < b) {T F F' : Finset κ} (hT : T.card = b)
    (hF : F ∈ Φ) (hF' : F' ∈ Φ) (hTF : T ⊆ F) (hTF' : T ⊆ F') : F = F' := by
  by_contra hne
  have h1 := hΦ F hF F' hF' hne
  have h2 := Finset.card_le_card (Finset.subset_inter hTF hTF')
  omega

/-- A family of `p`-subsets of a set of `d` points, no two of which have `b` common points, has at
most `C(d,b) / C(p,b)` members. -/
theorem packing_mul_le [Fintype κ] {p b : ℕ} {Φ : Finset (Finset κ)}
    (hp : ∀ F ∈ Φ, F.card = p)
    (hΦ : ∀ F ∈ Φ, ∀ F' ∈ Φ, F ≠ F' → (F ∩ F').card < b) :
    Φ.card * p.choose b ≤ (Fintype.card κ).choose b := by
  have hdisj : (Φ : Set (Finset κ)).PairwiseDisjoint fun F => F.powersetCard b := by
    intro F hF F' hF' hne
    refine Finset.disjoint_left.2 fun T hT hT' => hne ?_
    obtain ⟨h1, h1c⟩ := Finset.mem_powersetCard.1 hT
    obtain ⟨h2, _⟩ := Finset.mem_powersetCard.1 hT'
    exact block_unique hΦ h1c (Finset.mem_coe.1 hF) (Finset.mem_coe.1 hF') h1 h2
  have hc : ∀ F ∈ Φ, (F.powersetCard b).card = p.choose b := fun F hF => by
    rw [Finset.card_powersetCard, hp F hF]
  have hcard : (Φ.biUnion fun F => F.powersetCard b).card = Φ.card * p.choose b := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  have hsub : (Φ.biUnion fun F => F.powersetCard b) ⊆
      (Finset.univ : Finset κ).powersetCard b := by
    intro T hT
    obtain ⟨F, _, hTF⟩ := Finset.mem_biUnion.1 hT
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_powersetCard.1 hTF).2⟩
  have h := Finset.card_le_card hsub
  rw [hcard, Finset.card_powersetCard, Finset.card_univ] at h
  exact h

/-- The same bound as a quotient: the lower bound of Theorem D is at most its upper bound. -/
theorem packing_le_div [Fintype κ] {p b : ℕ} {Φ : Finset (Finset κ)} (hbp : b ≤ p)
    (hp : ∀ F ∈ Φ, F.card = p) (hΦ : ∀ F ∈ Φ, ∀ F' ∈ Φ, F ≠ F' → (F ∩ F').card < b) :
    Φ.card ≤ (Fintype.card κ).choose b / p.choose b :=
  (Nat.le_div_iff_mul_le (Nat.choose_pos hbp)).2 (packing_mul_le hp hΦ)

/-- Pairwise disjoint sets of `p` points of a set of `d` points: at most `d / p` of them. -/
theorem disjoint_blocks_le [Fintype κ] {p : ℕ} {Φ : Finset (Finset κ)} (hp1 : 1 ≤ p)
    (hp : ∀ F ∈ Φ, F.card = p) (hΦ : ∀ F ∈ Φ, ∀ F' ∈ Φ, F ≠ F' → Disjoint F F') :
    Φ.card ≤ Fintype.card κ / p := by
  have h := packing_le_div (b := 1) hp1 hp (fun F hF F' hF' hne => by
    rw [Finset.disjoint_iff_inter_eq_empty.1 (hΦ F hF F' hF' hne)]
    simp)
  rw [Nat.choose_one_right, Nat.choose_one_right] at h
  exact h

/-- A deck of `d` cards has `d / p` pairwise disjoint sets of `p` cards. -/
theorem disjoint_blocks_exist (d : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ Φ : Finset (Finset (Fin d)), Φ.card = d / p ∧ (∀ F ∈ Φ, F.card = p) ∧
      ∀ F ∈ Φ, ∀ F' ∈ Φ, F ≠ F' → Disjoint F F' := by
  obtain ⟨blk, hblk⟩ : ∃ blk : ℕ → Finset (Fin d), ∀ j (x : Fin d), x ∈ blk j ↔ x.val / p = j :=
    ⟨fun j => Finset.univ.filter fun x : Fin d => x.val / p = j, fun j x => by simp⟩
  have hcard : ∀ j, j < d / p → (blk j).card = p := by
    intro j hj
    have e : p * (j + 1) = p * j + p := by ring
    have h1 : p * (j + 1) ≤ p * (d / p) := Nat.mul_le_mul_left p hj
    have h2 := Nat.mul_div_le d p
    have hmap : (blk j).map Fin.valEmbedding = Finset.Ico (p * j) (p * j + p) := by
      ext x
      rw [Finset.mem_map, Finset.mem_Ico]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have h3 := Nat.div_add_mod y.val p
        have h4 := Nat.mod_lt y.val hp
        rw [(hblk j y).1 hy] at h3
        show p * j ≤ y.val ∧ y.val < p * j + p
        omega
      · rintro ⟨h3, h4⟩
        refine ⟨⟨x, by omega⟩, (hblk j _).2 ?_, rfl⟩
        show x / p = j
        exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact h3)
          (by rw [Nat.mul_comm, e]; exact h4)
    rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]
    omega
  have hdisj : ∀ j j', j ≠ j' → Disjoint (blk j) (blk j') := by
    intro j j' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    exact ((hblk j x).1 hx).symm.trans ((hblk j' x).1 hx')
  have hinj : Set.InjOn blk (Finset.range (d / p) : Set ℕ) := by
    intro j hj j' _ h
    by_contra hne
    have hc := hcard j (Finset.mem_range.1 (Finset.mem_coe.1 hj))
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (blk j).card by omega)
    refine Finset.disjoint_left.1 (hdisj j j' hne) hx ?_
    rw [← h]
    exact hx
  refine ⟨(Finset.range (d / p)).image blk, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro F hF
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hF
    exact hcard j (Finset.mem_range.1 hj)
  · intro F hF F' hF' hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hF
    obtain ⟨j', _, rfl⟩ := Finset.mem_image.1 hF'
    exact hdisj j j' fun h => hne (by rw [h])

/-- Two blocks of a Steiner system `S(b,p,d)` do not have `b` common points. -/
theorem steiner_packing {b : ℕ} {Φ : Finset (Finset κ)}
    (hS : ∀ T : Finset κ, T.card = b → ∃ F ∈ Φ, T ⊆ F ∧ ∀ F' ∈ Φ, T ⊆ F' → F' = F) :
    ∀ F ∈ Φ, ∀ F' ∈ Φ, F ≠ F' → (F ∩ F').card < b := by
  intro F hF F' hF' hne
  by_contra hcon
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := F ∩ F') (n := b) (by omega)
  obtain ⟨G, _, _, hG⟩ := hS T hTc
  have e1 := hG F hF (hT.trans Finset.inter_subset_left)
  have e2 := hG F' hF' (hT.trans Finset.inter_subset_right)
  exact hne (e1.trans e2.symm)

/-- A Steiner system `S(b,p,d)` has `C(d,b) / C(p,b)` blocks: every set of `b` points lies in
exactly one block. -/
theorem steiner_mul_eq [Fintype κ] {p b : ℕ} {Φ : Finset (Finset κ)}
    (hp : ∀ F ∈ Φ, F.card = p)
    (hS : ∀ T : Finset κ, T.card = b → ∃ F ∈ Φ, T ⊆ F ∧ ∀ F' ∈ Φ, T ⊆ F' → F' = F) :
    Φ.card * p.choose b = (Fintype.card κ).choose b := by
  refine le_antisymm (packing_mul_le hp (steiner_packing hS)) ?_
  have hc : ∀ F ∈ Φ, (F.powersetCard b).card = p.choose b := fun F hF => by
    rw [Finset.card_powersetCard, hp F hF]
  have hsub : (Finset.univ : Finset κ).powersetCard b ⊆ Φ.biUnion fun F => F.powersetCard b := by
    intro T hT
    obtain ⟨_, hTc⟩ := Finset.mem_powersetCard.1 hT
    obtain ⟨F, hF, hTF, _⟩ := hS T hTc
    exact Finset.mem_biUnion.2 ⟨F, hF, Finset.mem_powersetCard.2 ⟨hTF, hTc⟩⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.card_powersetCard, Finset.card_univ, Finset.sum_congr rfl hc, Finset.sum_const,
    smul_eq_mul] at h
  exact h

/-- The number of blocks of a Steiner system `S(b,p,d)` as a quotient; with `p = d - a` it is the
upper bound of Theorem D. -/
theorem steiner_card [Fintype κ] {p b : ℕ} {Φ : Finset (Finset κ)} (hbp : b ≤ p)
    (hp : ∀ F ∈ Φ, F.card = p)
    (hS : ∀ T : Finset κ, T.card = b → ∃ F ∈ Φ, T ⊆ F ∧ ∀ F' ∈ Φ, T ⊆ F' → F' = F) :
    Φ.card = (Fintype.card κ).choose b / p.choose b :=
  (Nat.div_eq_of_eq_mul_left (Nat.choose_pos hbp) (steiner_mul_eq hp hS).symm).symm

end Packing

end PerfectBounds

#print axioms PerfectBounds.choose_lt_two_mul
#print axioms PerfectBounds.choose_div_eq_one
#print axioms PerfectBounds.add_lt_of_two_mul_lt
#print axioms PerfectBounds.max_le_choose_sub_min
#print axioms PerfectBounds.block_unique
#print axioms PerfectBounds.packing_mul_le
#print axioms PerfectBounds.packing_le_div
#print axioms PerfectBounds.disjoint_blocks_le
#print axioms PerfectBounds.disjoint_blocks_exist
#print axioms PerfectBounds.steiner_packing
#print axioms PerfectBounds.steiner_mul_eq
#print axioms PerfectBounds.steiner_card

import Mathlib

/-!
Set-pair systems with unequal unions: a system with `C(a+b,a) - min(a,b)` pairs for all hand
sizes except `(1,1)`, and a skew system with `C(a+b,a)` pairs.
-/

open Finset

namespace SetPairs

/-- A set-pair system with parameters `(a, b)`. -/
structure IsSystem {ι γ : Type*} (a b : ℕ) (A B : ι → Finset γ) : Prop where
  cardA : ∀ i, (A i).card = a
  cardB : ∀ i, (B i).card = b
  disj : ∀ i, Disjoint (A i) (B i)
  cross : ∀ i k, i ≠ k → ¬ Disjoint (A i) (B k)

/-- A skew set-pair system: the sets of two different pairs meet only in one direction. -/
structure IsSkewSystem {N : ℕ} {γ : Type*} (a b : ℕ) (A B : Fin N → Finset γ) : Prop where
  cardA : ∀ i, (A i).card = a
  cardB : ∀ i, (B i).card = b
  disj : ∀ i, Disjoint (A i) (B i)
  cross : ∀ i k, i < k → ¬ Disjoint (A i) (B k)

/-- Complements in `S` of different sets of the same size: the first set meets the complement of
the second. -/
theorem not_disjoint_sdiff {γ : Type*} [DecidableEq γ] {S T T' : Finset γ} (hT : T ⊆ S)
    (hc : T.card = T'.card) (hne : T ≠ T') : ¬ Disjoint T (S \ T') := by
  intro hd
  apply hne
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) hc.ge
  by_contra hx'
  exact Finset.disjoint_left.1 hd hx (Finset.mem_sdiff.2 ⟨hT hx, hx'⟩)

/-- The number of `a`-subsets of an `(a+b)`-set `S` that contain a given `(a-1)`-subset. -/
theorem card_containing {γ : Type*} [DecidableEq γ] {a b : ℕ} (ha : 1 ≤ a) {S P : Finset γ}
    (hS : S.card = a + b) (hP : P ⊆ S) (hPc : P.card = a - 1) :
    ((S.powersetCard a).filter fun T => P ⊆ T).card = b + 1 := by
  have h : ((S.powersetCard a).filter fun T => P ⊆ T) = (S \ P).image fun x => insert x P := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hTS, hTc⟩, hPT⟩
      have h1 : (T \ P).card = 1 := by
        rw [Finset.card_sdiff_of_subset hPT]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
      have hx' : x ∈ T \ P := by rw [hx]; exact Finset.mem_singleton_self x
      obtain ⟨hxT, hxP⟩ := Finset.mem_sdiff.1 hx'
      refine ⟨x, ⟨hTS hxT, hxP⟩, ?_⟩
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hxT hPT) ?_
      rw [Finset.card_insert_of_notMem hxP]; omega
    · rintro ⟨x, ⟨hxS, hxP⟩, rfl⟩
      refine ⟨⟨Finset.insert_subset hxS hP, ?_⟩, Finset.subset_insert _ _⟩
      rw [Finset.card_insert_of_notMem hxP]; omega
  rw [h, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hP]
  · omega
  · intro x hx y hy hxy
    have hx' := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)).2
    have h1 : x ∈ insert y P := by
      have h2 : insert x P = insert y P := hxy
      rw [← h2]; exact Finset.mem_insert_self x P
    rcases Finset.mem_insert.1 h1 with h1 | h1
    · exact h1
    · exact absurd h1 hx'

/-- The system for `b ≤ a`, `a ≥ 2`. -/
theorem attained_aux {a b n N : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hn : n = a + b + 1)
    (hN : N = (a + b).choose a - b) :
    ∃ (A B : Fin N → Finset (Fin n)), IsSystem a b A B ∧ ∃ i k, A i ∪ B i ≠ A k ∪ B k := by
  classical
  subst hn
  let z : Fin (a + b + 1) := Fin.last _
  let S : Finset (Fin (a + b + 1)) := Finset.univ.erase z
  have hzS : z ∉ S := Finset.notMem_erase z _
  have hS : S.card = a + b := by
    show (Finset.univ.erase z).card = a + b
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq (s := S) (n := a - 1) (by omega)
  have hzP : z ∉ P := fun h => hzS (hP h)
  obtain ⟨B0, hB0, hB0c⟩ := Finset.exists_subset_card_eq (s := S \ P) (n := b)
    (by rw [Finset.card_sdiff_of_subset hP]; omega)
  have hB0S : B0 ⊆ S := hB0.trans Finset.sdiff_subset
  let Fam : Finset (Finset (Fin (a + b + 1))) := (S.powersetCard a).filter fun T => ¬ P ⊆ T
  have hFam : ∀ T : Fam, T.1 ⊆ S ∧ T.1.card = a ∧ ¬ P ⊆ T.1 := by
    intro T
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 T.2
    obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 h1
    exact ⟨h3, h4, h2⟩
  have hcard : Fintype.card (Option Fam) = N := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.powersetCard a) (fun T => P ⊆ T)
    rw [card_containing (by omega) hS hP hPc, Finset.card_powersetCard, hS] at h1
    have h2 : Fam.card = ((S.powersetCard a).filter fun T => ¬ P ⊆ T).card := rfl
    rw [Fintype.card_option, Fintype.card_coe]
    omega
  let A' : Option Fam → Finset (Fin (a + b + 1)) := fun o => o.elim (insert z P) fun T => T.1
  let B' : Option Fam → Finset (Fin (a + b + 1)) := fun o => o.elim B0 fun T => S \ T.1
  have sys : IsSystem a b A' B' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (_ | T)
      · show (insert z P).card = a
        rw [Finset.card_insert_of_notMem hzP]; omega
      · exact (hFam T).2.1
    · rintro (_ | T)
      · exact hB0c
      · show (S \ T.1).card = b
        rw [Finset.card_sdiff_of_subset (hFam T).1, (hFam T).2.1]; omega
    · rintro (_ | T)
      · show Disjoint (insert z P) B0
        rw [Finset.disjoint_insert_left]
        refine ⟨fun h => hzS (hB0S h), Finset.disjoint_left.2 fun x hx hx' => ?_⟩
        exact (Finset.mem_sdiff.1 (hB0 hx')).2 hx
      · exact Finset.disjoint_sdiff
    · rintro (_ | T) (_ | T') hne
      · exact absurd rfl hne
      · show ¬ Disjoint (insert z P) (S \ T'.1)
        intro hd
        refine (hFam T').2.2 fun x hx => ?_
        by_contra hx'
        exact Finset.disjoint_left.1 hd (Finset.mem_insert_of_mem hx)
          (Finset.mem_sdiff.2 ⟨hP hx, hx'⟩)
      · show ¬ Disjoint T.1 B0
        intro hd
        have h1 : T.1 ⊆ S \ B0 := fun x hx =>
          Finset.mem_sdiff.2 ⟨(hFam T).1 hx, Finset.disjoint_left.1 hd hx⟩
        have h2 : T.1 = S \ B0 := Finset.eq_of_subset_of_card_le h1 (by
          rw [Finset.card_sdiff_of_subset hB0S, (hFam T).2.1]; omega)
        refine (hFam T).2.2 fun x hx => ?_
        rw [h2]
        exact Finset.mem_sdiff.2 ⟨hP hx, fun hx' => (Finset.mem_sdiff.1 (hB0 hx')).2 hx⟩
      · refine not_disjoint_sdiff (hFam T).1 ((hFam T).2.1.trans (hFam T').2.1.symm) fun h => ?_
        exact hne (congrArg some (Subtype.ext h))
  -- a member of the family
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < P.card by omega)
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := S.erase x) (n := a)
    (by rw [Finset.card_erase_of_mem (hP hx)]; omega)
  have hTS : T ⊆ S := hT.trans (Finset.erase_subset _ _)
  have hTF : T ∈ Fam := Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hTS, hTc⟩,
    fun h => Finset.notMem_erase x S (hT (h hx))⟩
  let e : Fin N ≃ Option Fam := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => A' (e i), fun i => B' (e i),
    ⟨fun i => sys.cardA _, fun i => sys.cardB _, fun i => sys.disj _,
      fun i k hik => sys.cross _ _ (e.injective.ne hik)⟩,
    e.symm none, e.symm (some ⟨T, hTF⟩), ?_⟩
  simp only [Equiv.apply_symm_apply]
  show insert z P ∪ B0 ≠ T ∪ S \ T
  intro h
  have h1 : z ∈ T ∪ S \ T := by
    rw [← h]
    exact Finset.mem_union_left _ (Finset.mem_insert_self z P)
  rw [Finset.union_sdiff_of_subset hTS] at h1
  exact hzS h1

/-- For all `a, b ≥ 1`, not both 1, there is a set-pair system with `C(a+b,a) - min(a,b)` pairs
whose unions are not all equal. Its ground set has `a + b + 1` points. -/
theorem stability_attained {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : ¬ (a = 1 ∧ b = 1)) :
    ∃ (A B : Fin ((a + b).choose a - min a b) → Finset (Fin (a + b + 1))), IsSystem a b A B ∧
      ∃ i k, A i ∪ B i ≠ A k ∪ B k := by
  rcases le_total b a with h | h
  · exact attained_aux (by omega) hb rfl (by rw [min_eq_right h])
  · obtain ⟨A, B, sys, i, k, hik⟩ := attained_aux (a := b) (b := a) (n := a + b + 1)
      (N := (a + b).choose a - min a b) (by omega) ha (by omega)
      (by rw [min_eq_left h, Nat.choose_symm_add, Nat.add_comm a b])
    refine ⟨B, A, ⟨sys.cardB, sys.cardA, fun i => (sys.disj i).symm, fun i k hik hd => ?_⟩,
      i, k, ?_⟩
    · exact sys.cross k i hik.symm hd.symm
    · rw [Finset.union_comm (B i), Finset.union_comm (B k)]
      exact hik

/-- The skew version has no stability: for all `a, b ≥ 1` there is a skew system with `C(a+b,a)`
pairs whose unions are not all equal. -/
theorem skew_no_stability {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ (A B : Fin ((a + b).choose a) → Finset (Fin (a + b + a))), IsSkewSystem a b A B ∧
      ∃ i k, A i ∪ B i ≠ A k ∪ B k := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (a + b + a)))) (n := a + b) (by simp)
  have hSc : Sᶜ.card = a := by
    rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  have hcard : Fintype.card (S.powersetCard a) = (a + b).choose a := by
    rw [Fintype.card_coe, Finset.card_powersetCard, hS]
  let e : Fin ((a + b).choose a) ≃ S.powersetCard a := (Fintype.equivFinOfCardEq hcard).symm
  have he : ∀ i, (e i).1 ⊆ S ∧ (e i).1.card = a := fun i => Finset.mem_powersetCard.1 (e i).2
  have hC : 2 ≤ (a + b).choose a := by
    have h1 : (a + b).choose a = (a - 1 + b).choose (a - 1) + (a - 1 + b).choose a := by
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [show a + 1 + b = (a + b) + 1 by omega, Nat.choose_succ_succ]
      simp
    have h2 : 0 < (a - 1 + b).choose (a - 1) := Nat.choose_pos (by omega)
    have h3 : 0 < (a - 1 + b).choose a := Nat.choose_pos (by omega)
    omega
  refine ⟨fun i => if i.1 + 1 = (a + b).choose a then Sᶜ else (e i).1, fun i => S \ (e i).1,
    ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i k hik => ?_⟩, ?_⟩
  · by_cases hi : i.1 + 1 = (a + b).choose a
    · simpa only [hi, ite_true] using hSc
    · simpa only [hi, ite_false] using (he i).2
  · show (S \ (e i).1).card = b
    rw [Finset.card_sdiff_of_subset (he i).1, (he i).2]; omega
  · by_cases hi : i.1 + 1 = (a + b).choose a
    · simp only [hi, ite_true]
      exact Finset.disjoint_left.2 fun x hx hx' =>
        Finset.mem_compl.1 hx (Finset.mem_sdiff.1 hx').1
    · simp only [hi, ite_false]
      exact Finset.disjoint_sdiff
  · have hi : ¬ (i.1 + 1 = (a + b).choose a) := by
      have := k.2
      have : i.1 < k.1 := hik
      omega
    simp only [hi, ite_false]
    refine not_disjoint_sdiff (he i).1 ((he i).2.trans (he k).2.symm) fun h => ?_
    exact hik.ne (e.injective (Subtype.ext h))
  · refine ⟨⟨(a + b).choose a - 1, by omega⟩, ⟨0, by omega⟩, ?_⟩
    have h1 : (a + b).choose a - 1 + 1 = (a + b).choose a := by omega
    have h2 : ¬ (0 + 1 = (a + b).choose a) := by omega
    simp only [h1, h2, ite_true, ite_false]
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < Sᶜ.card by omega)
    intro h
    have h3 : x ∈ (e ⟨0, by omega⟩).1 ∪ S \ (e ⟨0, by omega⟩).1 := by
      rw [← h]
      exact Finset.mem_union_left _ hx
    rw [Finset.union_sdiff_of_subset (he _).1] at h3
    exact Finset.mem_compl.1 hx h3

/-! ### The systems with one-point sets `B i` and `a` pairs -/

/-- A system with parameters `(a, 1)` and `a` pairs: `B i = {q i}` with different points `q i`,
and `A i` consists of the points `q l`, `l ≠ i`, and one more point `p i`, which is none of the
points `q k`. -/
theorem one_point_system {a : ℕ} {γ : Type*} [DecidableEq γ] {A B : Fin a → Finset γ}
    (sys : IsSystem a 1 A B) :
    ∃ q p : Fin a → γ, Function.Injective q ∧ (∀ i k, p i ≠ q k) ∧ (∀ i, B i = {q i}) ∧
      ∀ i, A i = insert (p i) ((Finset.univ.erase i).image q) := by
  have hB : ∀ i, ∃ x, B i = {x} := fun i => Finset.card_eq_one.1 (sys.cardB i)
  choose q hq using hB
  have hmem : ∀ i k, i ≠ k → q k ∈ A i := by
    intro i k hik
    have := sys.cross i k hik
    rw [hq, Finset.disjoint_singleton_right] at this
    exact not_not.1 this
  have hnot : ∀ i, q i ∉ A i := by
    intro i
    have := sys.disj i
    rwa [hq, Finset.disjoint_singleton_right] at this
  have hinj : Function.Injective q := by
    intro i k h
    by_contra hik
    exact hnot i (h ▸ hmem i k hik)
  have himg : ∀ k : Fin a, ((Finset.univ.erase k).image q).card = a - 1 := by
    intro k
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ k)]
    simp
  have hsub : ∀ k : Fin a, (Finset.univ.erase k).image q ⊆ A k := by
    intro k x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    exact hmem k l (Finset.ne_of_mem_erase hl).symm
  have hrest : ∀ k : Fin a, ∃ x, A k \ (Finset.univ.erase k).image q = {x} := by
    intro k
    apply Finset.card_eq_one.1
    rw [Finset.card_sdiff_of_subset (hsub k), sys.cardA, himg]
    have := k.2
    omega
  choose p hp using hrest
  have hpA : ∀ k, p k ∈ A k ∧ p k ∉ (Finset.univ.erase k).image q := fun k => by
    have h : p k ∈ A k \ (Finset.univ.erase k).image q := by
      rw [hp k]
      exact Finset.mem_singleton_self _
    exact Finset.mem_sdiff.1 h
  refine ⟨q, p, hinj, fun i k h => ?_, hq, fun i => ?_⟩
  · by_cases hik : k = i
    · refine hnot i ?_
      rw [← hik, ← h, hik]
      exact (hpA i).1
    · refine (hpA i).2 ?_
      rw [h]
      exact Finset.mem_image_of_mem q (Finset.mem_erase.2 ⟨hik, Finset.mem_univ k⟩)
  · rw [Finset.insert_eq, ← hp i, Finset.sdiff_union_of_subset (hsub i)]

/-- Conversely every such choice of points is a system with parameters `(a, 1)` and `a` pairs, and
the unions of two of its pairs are equal if and only if their points `p i` are equal. -/
theorem one_point_system_conv {a : ℕ} {γ : Type*} [DecidableEq γ] {q p : Fin a → γ}
    (hq : Function.Injective q) (hpq : ∀ i k, p i ≠ q k) :
    IsSystem a 1 (fun i => insert (p i) ((Finset.univ.erase i).image q)) (fun i => {q i}) ∧
      ∀ i k, insert (p i) ((Finset.univ.erase i).image q) ∪ {q i} =
        insert (p k) ((Finset.univ.erase k).image q) ∪ {q k} ↔ p i = p k := by
  have hp : ∀ i (s : Finset (Fin a)), p i ∉ s.image q := by
    intro i s h
    obtain ⟨l, _, hl⟩ := Finset.mem_image.1 h
    exact hpq i l hl.symm
  have hU : ∀ i, insert (p i) ((Finset.univ.erase i).image q) ∪ {q i} =
      insert (p i) (Finset.univ.image q) := by
    intro i
    refine Finset.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · rcases Finset.mem_union.1 hx with h | h
      · rcases Finset.mem_insert.1 h with h | h
        · exact Finset.mem_insert.2 (Or.inl h)
        · exact Finset.mem_insert_of_mem (Finset.image_subset_image (Finset.erase_subset _ _) h)
      · rw [Finset.mem_singleton.1 h]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ i))
    · rcases Finset.mem_insert.1 hx with h | h
      · exact Finset.mem_union_left _ (Finset.mem_insert.2 (Or.inl h))
      · obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 h
        by_cases hl : l = i
        · rw [hl]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem q (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)))
  refine ⟨⟨fun i => ?_, fun i => Finset.card_singleton _, fun i => ?_, fun i k hik => ?_⟩,
    fun i k => ?_⟩
  · show (insert (p i) ((Finset.univ.erase i).image q)).card = a
    rw [Finset.card_insert_of_notMem (hp i _), Finset.card_image_of_injective _ hq,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have := i.2
    omega
  · show Disjoint (insert (p i) ((Finset.univ.erase i).image q)) {q i}
    rw [Finset.disjoint_singleton_right, Finset.mem_insert]
    rintro (h | h)
    · exact hpq i i h.symm
    · obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h
      exact Finset.ne_of_mem_erase hl (hq e)
  · show ¬ Disjoint (insert (p i) ((Finset.univ.erase i).image q)) {q k}
    rw [Finset.disjoint_singleton_right, not_not]
    exact Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem q (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩))
  · rw [hU i, hU k]
    constructor
    · intro h
      have h1 : p i ∈ insert (p k) (Finset.univ.image q) := by
        rw [← h]
        exact Finset.mem_insert_self _ _
      exact (Finset.mem_insert.1 h1).resolve_right (hp i _)
    · intro h
      rw [h]

end SetPairs

#print axioms SetPairs.stability_attained
#print axioms SetPairs.skew_no_stability
#print axioms SetPairs.one_point_system
#print axioms SetPairs.one_point_system_conv

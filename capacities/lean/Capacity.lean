import Mathlib

/-!
Weak key exchange from a deal of cards to two players, in the language of boxes.

A box is a set `X` of hands of the first player together with a set `Y` of hands of the second.
`D A B` says that the hands `A` and `B` can be dealt together (for cards: they are disjoint).
-/

open Finset

namespace CardBoxes

/-! ## Boxes, leaves and the closure, for any relation -/

section General

variable {α β : Type*}

/-- The box `(X, Y)` is an `N`-leaf: the pairs `D A B` of the box have values in an `N`-set, equal
for two pairs that share a hand, and all `N` values occur. -/
def IsLeaf (D : α → β → Prop) (N : ℕ) (X : Finset α) (Y : Finset β) : Prop :=
  ∃ f : α → β → Fin N,
    (∀ A ∈ X, ∀ B ∈ Y, ∀ B' ∈ Y, D A B → D A B' → f A B = f A B') ∧
    (∀ B ∈ Y, ∀ A ∈ X, ∀ A' ∈ X, D A B → D A' B → f A B = f A' B) ∧
    (∀ i : Fin N, ∃ A ∈ X, ∃ B ∈ Y, D A B ∧ f A B = i)

/-- Every hand of the box has at most one partner in the box. -/
def IsMatching (D : α → β → Prop) (X : Finset α) (Y : Finset β) : Prop :=
  (∀ A ∈ X, ∀ B ∈ Y, ∀ B' ∈ Y, D A B → D A B' → B = B') ∧
  (∀ B ∈ Y, ∀ A ∈ X, ∀ A' ∈ X, D A B → D A' B → A = A')

/-- The least family of boxes that contains the `N`-leaves and the boxes without a pair and is
closed under unions in one coordinate, the other coordinate fixed. -/
inductive InClosure [DecidableEq α] [DecidableEq β] (D : α → β → Prop) (N : ℕ) :
    Finset α → Finset β → Prop
  | leaf {X : Finset α} {Y : Finset β} : IsLeaf D N X Y → InClosure D N X Y
  | noPair {X : Finset α} {Y : Finset β} : (∀ A ∈ X, ∀ B ∈ Y, ¬ D A B) → InClosure D N X Y
  | unionLeft {X X' : Finset α} {Y : Finset β} :
      InClosure D N X Y → InClosure D N X' Y → InClosure D N (X ∪ X') Y
  | unionRight {X : Finset α} {Y Y' : Finset β} :
      InClosure D N X Y → InClosure D N X Y' → InClosure D N X (Y ∪ Y')

theorem IsLeaf.swap {D : α → β → Prop} {N : ℕ} {X : Finset α} {Y : Finset β}
    (h : IsLeaf D N X Y) : IsLeaf (fun B A => D A B) N Y X := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine ⟨fun B A => f A B, h2, h1, fun i => ?_⟩
  obtain ⟨A, hA, B, hB, hAB, hi⟩ := h3 i
  exact ⟨B, hB, A, hA, hAB, hi⟩

theorem InClosure.swap [DecidableEq α] [DecidableEq β] {D : α → β → Prop} {N : ℕ}
    {X : Finset α} {Y : Finset β} (h : InClosure D N X Y) :
    InClosure (fun B A => D A B) N Y X := by
  induction h with
  | leaf h => exact .leaf h.swap
  | noPair h => exact .noPair fun B hB A hA => h A hA B hB
  | unionLeft _ _ h1 h2 => exact .unionRight h1 h2
  | unionRight _ _ h1 h2 => exact .unionLeft h1 h2

/-- The closure contains the unions of any finite number of its boxes, first coordinate. -/
theorem InClosure.biUnionLeft [DecidableEq α] [DecidableEq β] {ι : Type*} [DecidableEq ι]
    {D : α → β → Prop} {N : ℕ} {Y : Finset β} (s : Finset ι) (F : ι → Finset α)
    (h : ∀ i ∈ s, InClosure D N (F i) Y) : InClosure D N (s.biUnion F) Y := by
  induction s using Finset.induction_on with
  | empty => exact .noPair (by simp)
  | insert i s _ ih =>
    rw [Finset.biUnion_insert]
    exact .unionLeft (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The closure contains the unions of any finite number of its boxes, second coordinate. -/
theorem InClosure.biUnionRight [DecidableEq α] [DecidableEq β] {ι : Type*} [DecidableEq ι]
    {D : α → β → Prop} {N : ℕ} {X : Finset α} (s : Finset ι) (F : ι → Finset β)
    (h : ∀ i ∈ s, InClosure D N X (F i)) : InClosure D N X (s.biUnion F) := by
  induction s using Finset.induction_on with
  | empty => exact .noPair (by simp)
  | insert i s _ ih =>
    rw [Finset.biUnion_insert]
    exact .unionRight (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A leaf stays a leaf when hands are added on one side, as long as no hand of this side has two
partners. -/
theorem IsLeaf.extend {D : α → β → Prop} {N : ℕ} {X X' : Finset α} {Y : Finset β}
    (hsub : X ⊆ X') (h : IsLeaf D N X Y) (hd : ∃ A ∈ X', ∃ B ∈ Y, D A B)
    (huniq : ∀ A ∈ X', ∀ B ∈ Y, ∀ B' ∈ Y, D A B → D A B' → B = B') : IsLeaf D N X' Y := by
  classical
  obtain ⟨f, _, h2, h3⟩ := h
  obtain ⟨A0, _, B0, _, _⟩ := hd
  let g : β → Fin N := fun B => if h : ∃ A, A ∈ X ∧ D A B then f h.choose B else f A0 B0
  refine ⟨fun _ B => g B, ?_, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  · intro A hA B hB B' hB' h h'
    show g B = g B'
    rw [huniq A hA B hB B' hB' h h']
  · intro i
    obtain ⟨A, hA, B, hB, hAB, hi⟩ := h3 i
    refine ⟨A, hsub hA, B, hB, hAB, ?_⟩
    have hex : ∃ A, A ∈ X ∧ D A B := ⟨A, hA, hAB⟩
    show g B = i
    have hg : g B = f hex.choose B := dite_eq_left hex
    rw [hg, ← hi]
    exact h2 B hB _ hex.choose_spec.1 A hA hex.choose_spec.2 hAB

/-- One union in the first coordinate. -/
theorem leaf_union_left [DecidableEq α] {D : α → β → Prop} {N : ℕ} {X X' : Finset α}
    {Y : Finset β} (hM : ∀ X Y, IsLeaf D N X Y → IsMatching D X Y)
    (h1 : (∃ A ∈ X, ∃ B ∈ Y, D A B) → IsLeaf D N X Y)
    (h2 : (∃ A ∈ X', ∃ B ∈ Y, D A B) → IsLeaf D N X' Y)
    (hd : ∃ A ∈ X ∪ X', ∃ B ∈ Y, D A B) : IsLeaf D N (X ∪ X') Y := by
  have huniq : ∀ A ∈ X ∪ X', ∀ B ∈ Y, ∀ B' ∈ Y, D A B → D A B' → B = B' := by
    intro A hA B hB B' hB' h h'
    rcases Finset.mem_union.1 hA with hA | hA
    · exact (hM _ _ (h1 ⟨A, hA, B, hB, h⟩)).1 A hA B hB B' hB' h h'
    · exact (hM _ _ (h2 ⟨A, hA, B, hB, h⟩)).1 A hA B hB B' hB' h h'
  obtain ⟨A, hA, B, hB, h⟩ := hd
  rcases Finset.mem_union.1 hA with hA' | hA'
  · exact (h1 ⟨A, hA', B, hB, h⟩).extend Finset.subset_union_left ⟨A, hA, B, hB, h⟩ huniq
  · exact (h2 ⟨A, hA', B, hB, h⟩).extend Finset.subset_union_right ⟨A, hA, B, hB, h⟩ huniq

/-- If every `N`-leaf is a matching, then every box of the closure that has a pair is itself an
`N`-leaf. -/
theorem box_union_matching [DecidableEq α] [DecidableEq β] {D : α → β → Prop} {N : ℕ}
    (hM : ∀ X Y, IsLeaf D N X Y → IsMatching D X Y) {X : Finset α} {Y : Finset β}
    (h : InClosure D N X Y) (hd : ∃ A ∈ X, ∃ B ∈ Y, D A B) : IsLeaf D N X Y := by
  induction h with
  | leaf h => exact h
  | noPair h =>
    obtain ⟨A, hA, B, hB, h'⟩ := hd
    exact absurd h' (h A hA B hB)
  | unionLeft _ _ h1 h2 => exact leaf_union_left hM h1 h2 hd
  | unionRight _ _ h1 h2 =>
    have hM' : ∀ Y X, IsLeaf (fun B A => D A B) N Y X → IsMatching (fun B A => D A B) Y X :=
      fun Y X h => ⟨(hM X Y h.swap).2, (hM X Y h.swap).1⟩
    refine (leaf_union_left hM' (fun h => (h1 ?_).swap) (fun h => (h2 ?_).swap) ?_).swap
    · obtain ⟨B, hB, A, hA, h⟩ := h; exact ⟨A, hA, B, hB, h⟩
    · obtain ⟨B, hB, A, hA, h⟩ := h; exact ⟨A, hA, B, hB, h⟩
    · obtain ⟨A, hA, B, hB, h⟩ := hd; exact ⟨B, hB, A, hA, h⟩

/-- Pairs that represent the values of a leaf, one of them chosen in advance. -/
theorem reps {D : α → β → Prop} {N : ℕ} {X : Finset α} {Y : Finset β} {f : α → β → Fin N}
    (h3 : ∀ i : Fin N, ∃ A ∈ X, ∃ B ∈ Y, D A B ∧ f A B = i)
    {A0 : α} (hA0 : A0 ∈ X) {B0 : β} (hB0 : B0 ∈ Y) (h0 : D A0 B0) :
    ∃ (A : Fin N → α) (B : Fin N → β), A (f A0 B0) = A0 ∧ B (f A0 B0) = B0 ∧
      ∀ i, A i ∈ X ∧ B i ∈ Y ∧ D (A i) (B i) ∧ f (A i) (B i) = i := by
  choose A hA B hB hAB hf using h3
  refine ⟨fun i => if i = f A0 B0 then A0 else A i, fun i => if i = f A0 B0 then B0 else B i,
    by simp, by simp, fun i => ?_⟩
  by_cases hi : i = f A0 B0
  · simp only [hi, ite_true]
    exact ⟨hA0, hB0, h0, trivial⟩
  · simp only [hi, ite_false]
    exact ⟨hA i, hB i, hAB i, hf i⟩

/-- A leaf from a value that depends on the second hand only. -/
theorem leaf_of_value {γ : Type*} [DecidableEq γ] {D : α → β → Prop} {N : ℕ} {X : Finset α}
    {Y : Finset β} (g : β → γ) (hN : 1 ≤ N)
    (h1 : ∀ A ∈ X, ∀ B ∈ Y, ∀ B' ∈ Y, D A B → D A B' → g B = g B')
    (S : Finset γ) (hS : N ≤ S.card) (h3 : ∀ c ∈ S, ∃ A ∈ X, ∃ B ∈ Y, D A B ∧ g B = c) :
    IsLeaf D N X Y := by
  classical
  obtain ⟨S', hS', hcard⟩ := Finset.exists_subset_card_eq hS
  let e : S' ≃ Fin N := S'.equivFinOfCardEq hcard
  let φ : γ → Fin N := fun c => if h : c ∈ S' then e ⟨c, h⟩ else ⟨0, hN⟩
  refine ⟨fun _ B => φ (g B), ?_, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  · intro A hA B hB B' hB' h h'
    show φ (g B) = φ (g B')
    rw [h1 A hA B hB B' hB' h h']
  · intro i
    obtain ⟨A, hA, B, hB, hAB, hc⟩ := h3 (e.symm i).1 (hS' (e.symm i).2)
    refine ⟨A, hA, B, hB, hAB, ?_⟩
    show φ (g B) = i
    rw [hc]
    have : φ (e.symm i).1 = e ⟨(e.symm i).1, (e.symm i).2⟩ := dite_eq_left (e.symm i).2
    rw [this]
    simp

end General

/-! ## Hands of cards -/

/-- The hands of `a` cards of a deck of `d` cards. -/
abbrev Hand (d a : ℕ) := {A : Finset (Fin d) // A.card = a}

/-- Two hands that can be dealt together. -/
def Disj {d a b : ℕ} (A : Hand d a) (B : Hand d b) : Prop := Disjoint A.1 B.1

/-- The full box, all hands of `a` cards and all hands of `b` cards of a deck of `d` cards, is in
the closure for the number `N`. -/
def FullBoxInClosure (a b d N : ℕ) : Prop :=
  InClosure (Disj (d := d) (a := a) (b := b)) N Finset.univ Finset.univ

theorem FullBoxInClosure.swap {a b d N : ℕ} (h : FullBoxInClosure a b d N) :
    FullBoxInClosure b a d N := by
  have h' := InClosure.swap h
  have e : (fun (B : Hand d b) (A : Hand d a) => Disj A B) = Disj := by
    funext B A
    exact propext disjoint_comm
  rw [e] at h'
  exact h'

/-- A set-pair system with parameters `(a, b)`. -/
structure IsSystem {ι γ : Type*} (a b : ℕ) (A B : ι → Finset γ) : Prop where
  cardA : ∀ i, (A i).card = a
  cardB : ∀ i, (B i).card = b
  disj : ∀ i, Disjoint (A i) (B i)
  cross : ∀ i k, i ≠ k → ¬ Disjoint (A i) (B k)

/-- The pentagon system: `A_i = {i, i+1}`, `B_i = {i+2, i+4}` modulo 5, up to names. -/
def IsPentagon {N : ℕ} {γ : Type*} [DecidableEq γ] (A B : Fin N → Finset γ) : Prop :=
  ∃ (σ : Fin N ≃ Fin 5) (p : Fin 5 → γ), Function.Injective p ∧
    ∀ i, A i = {p (σ i), p (σ i + 1)} ∧ B i = {p (σ i + 2), p (σ i + 4)}

/-- The stability theorem for set-pair systems, first part: with unequal unions a system has at
most `C(a+b,a) - min(a,b)` pairs, except for the pentagon system. -/
def SetPairStability (a b : ℕ) : Prop :=
  ∀ (n N : ℕ) (A B : Fin N → Finset (Fin n)), IsSystem a b A B →
    (∃ i k, A i ∪ B i ≠ A k ∪ B k) →
    N ≤ (a + b).choose a - min a b ∨ (a = 2 ∧ b = 2 ∧ N = 5 ∧ IsPentagon A B)

/-- A second partner for one of the sets of a system forces `N ≤ M`. -/
def SecondPartnerLE (a b M : ℕ) : Prop :=
  ∀ (n N : ℕ) (A B : Fin N → Finset (Fin n)) (v : Fin N), IsSystem a b A B →
    ((∃ B' : Finset (Fin n), B'.card = b ∧ B' ≠ B v ∧ Disjoint (A v) B' ∧
        ∀ k, k ≠ v → ¬ Disjoint (A k) B') ∨
      (∃ A' : Finset (Fin n), A'.card = a ∧ A' ≠ A v ∧ Disjoint A' (B v) ∧
        ∀ k, k ≠ v → ¬ Disjoint A' (B k))) →
    N ≤ M

/-- The weaker form of the stability theorem that the capacity needs: a second partner for one of
the sets forces `N ≤ C(a+b,a) - min(a,b)`. -/
def SecondPartnerBound (a b : ℕ) : Prop := SecondPartnerLE a b ((a + b).choose a - min a b)

theorem min_lt_choose (a b : ℕ) : min a b + 1 ≤ (a + b).choose a := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have key : ∀ a : ℕ, a + 1 ≤ (a + b).choose a := by
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        have h1 : (a + 1 + b).choose (a + 1) = (a + b).choose a + (a + b).choose (a + 1) := by
          rw [show a + 1 + b = (a + b) + 1 by omega, Nat.choose_succ_succ]
        have h2 : 0 < (a + b).choose (a + 1) := Nat.choose_pos (by omega)
        omega
    exact (Nat.add_le_add_right (min_le_left a b) 1).trans (key a)

/-! ### The pentagon has no second partner -/

theorem path_cover {γ : Type*} [DecidableEq γ] (q : Fin 5 → γ) (hq : Function.Injective q)
    (T : Finset γ) (hT : T.card = 2) (h1 : ¬ Disjoint {q 0, q 1} T) (h2 : ¬ Disjoint {q 1, q 2} T)
    (h3 : ¬ Disjoint {q 2, q 3} T) (h4 : ¬ Disjoint {q 3, q 4} T) : T = {q 1, q 3} := by
  have meet : ∀ x y : γ, ¬ Disjoint {x, y} T → x ∈ T ∨ y ∈ T := by
    intro x y h
    by_contra h'
    push Not at h'
    exact h (by simp [Finset.disjoint_insert_left, h'.1, h'.2])
  have three : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → q i ∈ T → q j ∈ T → q k ∈ T → False := by
    intro i j k hij hik hjk hi hj hk
    have hsub : ({q i, q j, q k} : Finset γ) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({q i, q j, q k} : Finset γ).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, hq.ne hij, hq.ne hik, hq.ne hjk, rfl⟩
    have := Finset.card_le_card hsub
    omega
  have m1 := meet _ _ h1
  have m2 := meet _ _ h2
  have m3 := meet _ _ h3
  have m4 := meet _ _ h4
  have t024 := three 0 2 4 (by decide) (by decide) (by decide)
  have t023 := three 0 2 3 (by decide) (by decide) (by decide)
  have t124 := three 1 2 4 (by decide) (by decide) (by decide)
  have hq1 : q 1 ∈ T := by tauto
  have hq3 : q 3 ∈ T := by tauto
  have hsub : ({q 1, q 3} : Finset γ) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [hT, Finset.card_pair (hq.ne (by decide))]

theorem pentagon_second_B {N : ℕ} {γ : Type*} [DecidableEq γ] {A B : Fin N → Finset γ}
    (h : IsPentagon A B) (v : Fin N) (T : Finset γ) (hT : T.card = 2)
    (hm : ∀ k, k ≠ v → ¬ Disjoint (A k) T) : T = B v := by
  obtain ⟨σ, p, hp, hAB⟩ := h
  rw [(hAB v).2]
  have M : ∀ c, c ≠ σ v → ¬ Disjoint ({p c, p (c + 1)} : Finset γ) T := by
    intro c hc
    have h1 := hm (σ.symm c) (fun h => hc (by rw [← h]; simp))
    rw [(hAB _).1] at h1
    simpa using h1
  generalize σ v = j at M
  have e : ∀ j : Fin 5, (j + 1 + 0 ≠ j ∧ j + 1 + 1 ≠ j ∧ j + 1 + 2 ≠ j ∧ j + 1 + 3 ≠ j) ∧
      (j + 1 + 0 + 1 = j + 1 + 1 ∧ j + 1 + 1 + 1 = j + 1 + 2 ∧ j + 1 + 2 + 1 = j + 1 + 3 ∧
        j + 1 + 3 + 1 = j + 1 + 4) ∧ (j + 1 + 1 = j + 2 ∧ j + 1 + 3 = j + 4) := by decide
  obtain ⟨⟨n0, n1, n2, n3⟩, ⟨e0, e1, e2, e3⟩, e4, e5⟩ := e j
  have inj : ∀ j c c' : Fin 5, j + 1 + c = j + 1 + c' → c = c' := by decide
  have m0 := M _ n0
  have m1 := M _ n1
  have m2 := M _ n2
  have m3 := M _ n3
  rw [e0] at m0
  rw [e1] at m1
  rw [e2] at m2
  rw [e3] at m3
  have := path_cover (fun c => p (j + 1 + c)) (fun c c' h => inj j c c' (hp h)) T hT m0 m1 m2 m3
  rw [← e4, ← e5]
  exact this

theorem pentagon_second_A {N : ℕ} {γ : Type*} [DecidableEq γ] {A B : Fin N → Finset γ}
    (h : IsPentagon A B) (v : Fin N) (T : Finset γ) (hT : T.card = 2)
    (hm : ∀ k, k ≠ v → ¬ Disjoint T (B k)) : T = A v := by
  obtain ⟨σ, p, hp, hAB⟩ := h
  rw [(hAB v).1]
  have M : ∀ c, c ≠ σ v → ¬ Disjoint ({p (c + 2), p (c + 4)} : Finset γ) T := by
    intro c hc
    have h1 := hm (σ.symm c) (fun h => hc (by rw [← h]; simp))
    rw [(hAB _).2, disjoint_comm] at h1
    simpa using h1
  generalize σ v = j at M
  have e : ∀ j : Fin 5, (j + 2 ≠ j ∧ j + 4 ≠ j ∧ j + 1 ≠ j ∧ j + 3 ≠ j) ∧
      (j + 2 + 2 = j + 4 + 2 * 0 ∧ j + 2 + 4 = j + 4 + 2 * 1) ∧
      (j + 4 + 2 = j + 4 + 2 * 1 ∧ j + 4 + 4 = j + 4 + 2 * 2) ∧
      (j + 1 + 2 = j + 4 + 2 * 2 ∧ j + 1 + 4 = j + 4 + 2 * 3) ∧
      (j + 3 + 2 = j + 4 + 2 * 3 ∧ j + 3 + 4 = j + 4 + 2 * 4) ∧
      (j + 4 + 2 * 1 = j + 1 ∧ j + 4 + 2 * 3 = j) := by decide
  obtain ⟨⟨n0, n1, n2, n3⟩, ⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, e4, e5⟩ := e j
  have inj : ∀ j c c' : Fin 5, j + 4 + 2 * c = j + 4 + 2 * c' → c = c' := by decide
  have m0 := M _ n0
  have m1 := M _ n1
  have m2 := M _ n2
  have m3 := M _ n3
  rw [a0, b0] at m0
  rw [a1, b1] at m1
  rw [a2, b2] at m2
  rw [a3, b3] at m3
  have h' : T = {p (j + 4 + 2 * 1), p (j + 4 + 2 * 3)} :=
    path_cover (fun c => p (j + 4 + 2 * c)) (fun c c' h => inj j c c' (hp h)) T hT m0 m1 m2 m3
  rw [e4, e5] at h'
  rw [h', Finset.pair_comm]

/-! ### From the stability theorem to the second partner -/

theorem eq_of_union_eq {γ : Type*} [DecidableEq γ] {A B B' : Finset γ} (h : Disjoint A B)
    (h' : Disjoint A B') (hu : A ∪ B = A ∪ B') : B = B' := by
  rw [Finset.disjoint_left] at h h'
  ext x
  have hx := Finset.ext_iff.1 hu x
  simp only [Finset.mem_union] at hx
  have := @h x
  have := @h' x
  tauto

theorem IsSystem.updateB {a b N : ℕ} {γ : Type*} {A B : Fin N → Finset γ} (sys : IsSystem a b A B)
    {v : Fin N} {B' : Finset γ} (hc : B'.card = b) (hd : Disjoint (A v) B')
    (hm : ∀ k, k ≠ v → ¬ Disjoint (A k) B') : IsSystem a b A (Function.update B v B') := by
  refine ⟨sys.cardA, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i = v
    · subst hi; simpa using hc
    · simpa [hi] using sys.cardB i
  · by_cases hi : i = v
    · subst hi; simpa using hd
    · simpa [hi] using sys.disj i
  · by_cases hj : j = v
    · subst hj; simpa using hm i hij
    · simpa [hj] using sys.cross i j hij

theorem IsSystem.updateA {a b N : ℕ} {γ : Type*} {A B : Fin N → Finset γ} (sys : IsSystem a b A B)
    {v : Fin N} {A' : Finset γ} (hc : A'.card = a) (hd : Disjoint A' (B v))
    (hm : ∀ k, k ≠ v → ¬ Disjoint A' (B k)) : IsSystem a b (Function.update A v A') B := by
  refine ⟨fun i => ?_, sys.cardB, fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i = v
    · subst hi; simpa using hc
    · simpa [hi] using sys.cardA i
  · by_cases hi : i = v
    · subst hi; simpa using hd
    · simpa [hi] using sys.disj i
  · by_cases hi : i = v
    · subst hi; simpa using hm j (Ne.symm hij)
    · simpa [hi] using sys.cross i j hij

theorem secondPartner_of_stability {a b : ℕ} (h : SetPairStability a b) :
    SecondPartnerBound a b := by
  intro n N A B v sys hs
  by_contra hN
  have hmin := min_lt_choose a b
  have hN2 : 2 ≤ N := by omega
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN2
  obtain ⟨k, hk⟩ := exists_ne v
  rcases hs with ⟨B', hc, hne, hd, hm⟩ | ⟨A', hc, hne, hd, hm⟩
  · have sys' := sys.updateB hc hd hm
    have hv : Function.update B v B' v = B' := by simp
    have hk' : Function.update B v B' k = B k := by simp [hk]
    by_cases hu : ∃ i k, A i ∪ B i ≠ A k ∪ B k
    · rcases h n N A B sys hu with h1 | ⟨rfl, rfl, _, hp⟩
      · exact hN h1
      · exact hne (pentagon_second_B hp v B' hc hm)
    · by_cases hu' : ∃ i k, A i ∪ Function.update B v B' i ≠ A k ∪ Function.update B v B' k
      · rcases h n N _ _ sys' hu' with h1 | ⟨rfl, rfl, _, hp⟩
        · exact hN h1
        · refine hne ?_
          have := pentagon_second_B hp v (B v) (sys.cardB v) (fun i hi => sys.cross i v hi)
          rw [hv] at this
          exact this.symm
      · push Not at hu hu'
        have h1 := hu v k
        have h2 := hu' v k
        rw [hv, hk'] at h2
        exact hne (eq_of_union_eq hd (sys.disj v) (h2.trans h1.symm))
  · have sys' := sys.updateA hc hd hm
    have hv : Function.update A v A' v = A' := by simp
    have hk' : Function.update A v A' k = A k := by simp [hk]
    by_cases hu : ∃ i k, A i ∪ B i ≠ A k ∪ B k
    · rcases h n N A B sys hu with h1 | ⟨rfl, rfl, _, hp⟩
      · exact hN h1
      · exact hne (pentagon_second_A hp v A' hc hm)
    · by_cases hu' : ∃ i k, Function.update A v A' i ∪ B i ≠ Function.update A v A' k ∪ B k
      · rcases h n N _ _ sys' hu' with h1 | ⟨rfl, rfl, _, hp⟩
        · exact hN h1
        · refine hne ?_
          have := pentagon_second_A hp v (A v) (sys.cardA v) (fun i hi => sys.cross v i hi.symm)
          rw [hv] at this
          exact this.symm
      · push Not at hu hu'
        have h1 := hu v k
        have h2 := hu' v k
        rw [hv, hk'] at h2
        have h3 : B v ∪ A' = B v ∪ A v := by
          rw [Finset.union_comm _ A', Finset.union_comm _ (A v)]
          exact h2.trans h1.symm
        exact hne (eq_of_union_eq hd.symm (sys.disj v).symm h3)

/-! ### The upper bound -/

/-- Above the bound every leaf is a matching. -/
theorem leaf_matching {a b d M N : ℕ} (h : SecondPartnerLE a b M) (hN : M < N) (X : Finset (Hand d a)) (Y : Finset (Hand d b))
    (hL : IsLeaf Disj N X Y) : IsMatching Disj X Y := by
  obtain ⟨f, h1, h2, h3⟩ := hL
  have main : ∀ A0 ∈ X, ∀ B0 ∈ Y, Disj A0 B0 →
      (∀ B' ∈ Y, Disj A0 B' → B' = B0) ∧ (∀ A' ∈ X, Disj A' B0 → A' = A0) := by
    intro A0 hA0 B0 hB0 h0
    obtain ⟨A, B, eA, eB, hr⟩ := reps h3 hA0 hB0 h0
    have sys : IsSystem a b (fun i => (A i).1) (fun i => (B i).1) := by
      refine ⟨fun i => (A i).2, fun i => (B i).2, fun i => (hr i).2.2.1, fun i k hik hd => hik ?_⟩
      obtain ⟨hAi, hBi, hdi, hfi⟩ := hr i
      obtain ⟨hAk, hBk, hdk, hfk⟩ := hr k
      rw [← hfi, h1 _ hAi _ hBi _ hBk hdi hd, h2 _ hBk _ hAi _ hAk hd hdk, hfk]
    constructor
    · intro B' hB' hd
      by_contra hne
      have := h d N _ _ (f A0 B0) sys (Or.inl ⟨B'.1, B'.2, ?_, ?_, ?_⟩)
      · omega
      · intro e
        exact hne (Subtype.ext (by rw [e, eB]))
      · show Disjoint (A (f A0 B0)).1 B'.1
        rw [eA]; exact hd
      · intro k hk hdk
        obtain ⟨hAk, hBk, hdk', hfk⟩ := hr k
        apply hk
        rw [← hfk, h1 _ hAk _ hBk _ hB' hdk' hdk, h2 _ hB' _ hAk _ hA0 hdk hd,
          h1 _ hA0 _ hB' _ hB0 hd h0]
    · intro A' hA' hd
      by_contra hne
      have := h d N _ _ (f A0 B0) sys (Or.inr ⟨A'.1, A'.2, ?_, ?_, ?_⟩)
      · omega
      · intro e
        exact hne (Subtype.ext (by rw [e, eA]))
      · show Disjoint A'.1 (B (f A0 B0)).1
        rw [eB]; exact hd
      · intro k hk hdk
        obtain ⟨hAk, hBk, hdk', hfk⟩ := hr k
        apply hk
        rw [← hfk, h2 _ hBk _ hAk _ hA' hdk' hdk, h1 _ hA' _ hBk _ hB0 hdk hd,
          h2 _ hB0 _ hA' _ hA0 hd h0]
  exact ⟨fun A hA B hB B' hB' h h' => ((main A hA B hB h).1 B' hB' h').symm,
    fun B hB A hA A' hA' h h' => ((main A hA B hB h).2 A' hA' h').symm⟩

/-- In the full box some hand has two partners as soon as a card is left over. -/
theorem two_partners {a b d : ℕ} (hb : 1 ≤ b) (hd : a + b + 1 ≤ d) :
    ∃ (A : Hand d a) (B B' : Hand d b), B ≠ B' ∧ Disj A B ∧ Disj A B' := by
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin d))) (n := a)
    (by simp; omega)
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := Aᶜ) (n := b + 1)
    (by rw [Finset.card_compl, Fintype.card_fin, hA]; omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
  have hAT : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact Finset.mem_compl.1 (hT hz') hz
  refine ⟨⟨A, hA⟩, ⟨T.erase x, by rw [Finset.card_erase_of_mem hx]; omega⟩,
    ⟨T.erase y, by rw [Finset.card_erase_of_mem hy]; omega⟩, ?_, ?_, ?_⟩
  · intro e
    have e' : T.erase x = T.erase y := congrArg Subtype.val e
    have : y ∈ T.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
    rw [e'] at this
    exact Finset.notMem_erase y T this
  · exact hAT.mono_right (Finset.erase_subset _ _)
  · exact hAT.mono_right (Finset.erase_subset _ _)

/-- Upper bound for the weak capacity from a second partner bound. -/
theorem wcap_upper_of_secondPartner {a b d M N : ℕ} (hb : 1 ≤ b) (hd : a + b + 1 ≤ d)
    (h : SecondPartnerLE a b M) (hN : M < N) :
    ¬ FullBoxInClosure a b d N := by
  intro hc
  obtain ⟨A, B, B', hne, h1, h2⟩ := two_partners (a := a) hb hd
  have hL := box_union_matching (leaf_matching h hN) hc
    ⟨A, Finset.mem_univ _, B, Finset.mem_univ _, h1⟩
  exact hne ((leaf_matching h hN _ _ hL).1 A (Finset.mem_univ _) B (Finset.mem_univ _) B'
    (Finset.mem_univ _) h1 h2)

/-- Upper bound for the weak capacity from the stability theorem for set-pair systems. -/
theorem wcap_upper_of_stability {a b d N : ℕ} (hb : 1 ≤ b) (hd : a + b + 1 ≤ d)
    (h : SetPairStability a b) (hN : (a + b).choose a - min a b < N) :
    ¬ FullBoxInClosure a b d N :=
  wcap_upper_of_secondPartner hb hd (secondPartner_of_stability h) hN

/-! ### One player with one card: no hypothesis -/

theorem secondPartner_one {a : ℕ} (ha : 1 ≤ a) : SecondPartnerBound a 1 := by
  intro n N A B v sys hs
  have hC : (a + 1).choose a - min a 1 = a := by
    rw [Nat.choose_succ_self_right, min_eq_right ha]
    omega
  rw [hC]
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
  have himg : ∀ k : Fin N, ((Finset.univ.erase k).image q).card = N - 1 := by
    intro k
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ k)]
    simp
  have hsub : ∀ k : Fin N, (Finset.univ.erase k).image q ⊆ A k := by
    intro k x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    exact hmem k l (Finset.ne_of_mem_erase hl).symm
  rcases hs with ⟨B', hc, hne, hd, hm⟩ | ⟨A', hc, hne, hd, hm⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hc
    rw [Finset.disjoint_singleton_right] at hd
    by_cases hN : N ≤ 1
    · omega
    · have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨k, hk⟩ := exists_ne v
      have hxk : x ∈ A k := by
        have := hm k hk
        rw [Finset.disjoint_singleton_right] at this
        exact not_not.1 this
      have hxi : x ∉ (Finset.univ.erase k).image q := by
        intro hx
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hx
        by_cases hl : l = v
        · subst hl
          exact hne (hq l).symm
        · exact hd (hmem v l (Ne.symm hl))
      have h1 : (insert x ((Finset.univ.erase k).image q)).card = N - 1 + 1 := by
        rw [Finset.card_insert_of_notMem hxi, himg]
      have h2 := Finset.card_le_card (Finset.insert_subset hxk (hsub k))
      rw [h1, sys.cardA k] at h2
      omega
  · have hsub' : (Finset.univ.erase v).image q ⊆ A' := by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
      have := hm l (Finset.ne_of_mem_erase hl)
      rw [hq, Finset.disjoint_singleton_right] at this
      exact not_not.1 this
    by_contra hN
    have e1 := Finset.eq_of_subset_of_card_le (hsub v) (by rw [himg, sys.cardA]; omega)
    have e2 := Finset.eq_of_subset_of_card_le hsub' (by rw [himg, hc]; omega)
    exact hne (e2.symm.trans e1)

/-! ## Bollobas' inequality and its equality case -/

section Bollobas

variable {ι γ : Type*} [DecidableEq γ]

/-- The weight of a pair of sets. -/
def weight (A B : Finset γ) : ℚ := (((A.card + B.card).choose A.card : ℕ) : ℚ)⁻¹

theorem choose_step (a b : ℕ) :
    ((b + 1 : ℕ) : ℚ) * (((a + b).choose a : ℕ) : ℚ)⁻¹ =
      ((a + b + 1 : ℕ) : ℚ) * (((a + (b + 1)).choose a : ℕ) : ℚ)⁻¹ := by
  have h := Nat.add_one_mul_choose_eq (a + b) b
  have h1 : (a + b).choose b = (a + b).choose a := Nat.choose_symm_add.symm
  have h2 : (a + b + 1).choose (b + 1) = (a + (b + 1)).choose a :=
    (Nat.choose_symm_add (a := a) (b := b + 1)).symm
  rw [h1, h2] at h
  have p1 : (((a + b).choose a : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have p2 : (((a + (b + 1)).choose a : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have h' : ((a + b + 1 : ℕ) : ℚ) * (((a + b).choose a : ℕ) : ℚ) =
      (((a + (b + 1)).choose a : ℕ) : ℚ) * ((b + 1 : ℕ) : ℚ) := by exact_mod_cast h
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff p1 p2, h', mul_comm]

/-- The average of the weight over the first point of a random order. -/
theorem weight_average {G A B : Finset γ} (hA : A ⊆ G) (hB : B ⊆ G) (hd : Disjoint A B)
    (hne : B.Nonempty) :
    ∑ x ∈ G, (if x ∉ A then weight A (B.erase x) else 0) = (G.card : ℚ) * weight A B := by
  have hU : A ∪ B ⊆ G := Finset.union_subset hA hB
  rw [← Finset.sum_sdiff hU, Finset.sum_union hd]
  have s1 : ∑ x ∈ G \ (A ∪ B), (if x ∉ A then weight A (B.erase x) else 0) =
      ((G \ (A ∪ B)).card : ℚ) * weight A B := by
    rw [Finset.sum_congr rfl (g := fun _ => weight A B), Finset.sum_const, nsmul_eq_mul]
    intro x hx
    have hx' := (Finset.mem_sdiff.1 hx).2
    rw [Finset.mem_union, not_or] at hx'
    rw [ite_eq_left hx'.1, Finset.erase_eq_of_notMem hx'.2]
  have s2 : ∑ x ∈ A, (if x ∉ A then weight A (B.erase x) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => ite_eq_right (not_not.2 hx)
  obtain ⟨b, hb⟩ : ∃ b, B.card = b + 1 := ⟨B.card - 1, by have := hne.card_pos; omega⟩
  have s3 : ∑ x ∈ B, (if x ∉ A then weight A (B.erase x) else 0) =
      ((b + 1 : ℕ) : ℚ) * (((A.card + b).choose A.card : ℕ) : ℚ)⁻¹ := by
    rw [Finset.sum_congr rfl (g := fun _ => (((A.card + b).choose A.card : ℕ) : ℚ)⁻¹),
      Finset.sum_const, nsmul_eq_mul, hb]
    intro x hx
    rw [ite_eq_left (Finset.disjoint_right.1 hd hx)]
    unfold weight
    rw [Finset.card_erase_of_mem hx, hb, Nat.add_sub_cancel]
  rw [s1, s2, s3, choose_step]
  have hc : (G \ (A ∪ B)).card + (A.card + b + 1) = G.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hU
    rw [Finset.card_union_of_disjoint hd, hb] at h1
    omega
  have hw : weight A B = (((A.card + (b + 1)).choose A.card : ℕ) : ℚ)⁻¹ := by
    unfold weight
    rw [hb]
  rw [← hw, ← hc, zero_add, ← add_mul, ← Nat.cast_add]

/-- Bollobas' inequality for sets of any sizes, and in the case of equality some pair occurs in
every order of the ground set: all of `B i` comes before all of `A i`. -/
theorem weighted_bollobas [DecidableEq ι] (A : ι → Finset γ) : ∀ (n : ℕ) (G : Finset γ)
    (s : Finset ι) (B : ι → Finset γ), G.card = n →
    (∀ i ∈ s, A i ⊆ G ∧ B i ⊆ G ∧ Disjoint (A i) (B i)) →
    (∀ i ∈ s, ∀ k ∈ s, i ≠ k → ¬ Disjoint (A i) (B k)) →
    ∑ i ∈ s, weight (A i) (B i) ≤ 1 ∧
      (∑ i ∈ s, weight (A i) (B i) = 1 → ∀ l : List γ, l.Nodup → l.toFinset = G →
        ∃ i ∈ s, ∃ m, B i ⊆ (l.take m).toFinset ∧ Disjoint (A i) (l.take m).toFinset) := by
  intro n
  induction n with
  | zero =>
    intro G s B hG hs hc
    have hG' : G = ∅ := Finset.card_eq_zero.1 hG
    subst hG'
    have hB : ∀ i ∈ s, A i = ∅ ∧ B i = ∅ := fun i hi =>
      ⟨Finset.subset_empty.1 (hs i hi).1, Finset.subset_empty.1 (hs i hi).2.1⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
    · simp
    · have hs1 : s = {i0} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hi0, fun k hk => ?_⟩
        by_contra hne
        exact hc k hk i0 hi0 hne (by rw [(hB i0 hi0).2]; exact Finset.disjoint_empty_right _)
      refine ⟨?_, fun _ l _ _ => ⟨i0, hi0, 0, by simp [(hB i0 hi0).2], by simp⟩⟩
      rw [hs1, Finset.sum_singleton]
      simp [weight, (hB i0 hi0).1, (hB i0 hi0).2]
  | succ n ih =>
    intro G s B hG hs hc
    by_cases h0 : ∃ i0 ∈ s, B i0 = ∅
    · obtain ⟨i0, hi0, hB0⟩ := h0
      have hs1 : s = {i0} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hi0, fun k hk => ?_⟩
        by_contra hne
        exact hc k hk i0 hi0 hne (by rw [hB0]; exact Finset.disjoint_empty_right _)
      refine ⟨?_, fun _ l _ _ => ⟨i0, hi0, 0, by simp [hB0], by simp⟩⟩
      rw [hs1, Finset.sum_singleton]
      simp [weight, hB0]
    · push Not at h0
      have hne : ∀ i ∈ s, (B i).Nonempty := h0
      let s' : γ → Finset ι := fun x => s.filter fun i => x ∉ A i
      let g : γ → ℚ := fun x => ∑ i ∈ s' x, weight (A i) ((B i).erase x)
      have step : ∀ x ∈ G, g x ≤ 1 ∧ (g x = 1 → ∀ l : List γ, l.Nodup →
          l.toFinset = G.erase x → ∃ i ∈ s' x, ∃ m, (B i).erase x ⊆ (l.take m).toFinset ∧
            Disjoint (A i) (l.take m).toFinset) := by
        intro x hx
        refine ih (G.erase x) (s' x) (fun i => (B i).erase x)
          (by rw [Finset.card_erase_of_mem hx]; omega) ?_ ?_
        · intro i hi
          obtain ⟨hi, hxi⟩ := Finset.mem_filter.1 hi
          obtain ⟨h1, h2, h3⟩ := hs i hi
          exact ⟨Finset.subset_erase.2 ⟨h1, hxi⟩, Finset.erase_subset_erase _ h2,
            h3.mono_right (Finset.erase_subset _ _)⟩
        · intro i hi k hk hik hd
          obtain ⟨hi, hxi⟩ := Finset.mem_filter.1 hi
          obtain ⟨hk, _⟩ := Finset.mem_filter.1 hk
          refine hc i hi k hk hik (Finset.disjoint_left.2 fun y hy hy' => ?_)
          have hyx : y ≠ x := fun e => hxi (e ▸ hy)
          exact Finset.disjoint_left.1 hd hy (Finset.mem_erase.2 ⟨hyx, hy'⟩)
      have hsum : ∑ x ∈ G, g x = ((n + 1 : ℕ) : ℚ) * ∑ i ∈ s, weight (A i) (B i) := by
        have e1 : ∀ x ∈ G, g x = ∑ i ∈ s, if x ∉ A i then weight (A i) ((B i).erase x) else 0 :=
          fun x _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨h1, h2, h3⟩ := hs i hi
        rw [weight_average h1 h2 h3 (hne i hi), hG]
      have hone : ∑ _x ∈ G, (1 : ℚ) = ((n + 1 : ℕ) : ℚ) := by
        rw [Finset.sum_const, hG, nsmul_eq_mul, mul_one]
      have hpos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) :=
        Nat.cast_pos.2 (Nat.succ_pos n)
      have hle : ∀ x ∈ G, g x ≤ 1 := fun x hx => (step x hx).1
      constructor
      · have h1 := Finset.sum_le_sum hle
        rw [hsum, hone] at h1
        have h2 : ((n + 1 : ℕ) : ℚ) * ∑ i ∈ s, weight (A i) (B i) ≤ ((n + 1 : ℕ) : ℚ) * 1 := by
          rw [mul_one]; exact h1
        exact le_of_mul_le_mul_left h2 hpos
      · intro h1 l hl hlG
        have h2 : ∀ x ∈ G, g x = 1 := by
          refine (Finset.sum_eq_sum_iff_of_le hle).1 ?_
          rw [hsum, hone, h1, mul_one]
        cases l with
        | nil =>
          exfalso
          rw [List.toFinset_nil] at hlG
          rw [← hlG, Finset.card_empty] at hG
          omega
        | cons x l =>
          rw [List.nodup_cons] at hl
          rw [List.toFinset_cons] at hlG
          have hxG : x ∈ G := by rw [← hlG]; exact Finset.mem_insert_self _ _
          have hxl : x ∉ l.toFinset := fun h => hl.1 (List.mem_toFinset.1 h)
          obtain ⟨i, hi, m, h3, h4⟩ := (step x hxG).2 (h2 x hxG) l hl.2
            (by rw [← hlG, Finset.erase_insert hxl])
          obtain ⟨hi, hxi⟩ := Finset.mem_filter.1 hi
          refine ⟨i, hi, m + 1, ?_, ?_⟩
          · rw [List.take_succ_cons, List.toFinset_cons]
            intro y hy
            by_cases hyx : y = x
            · rw [hyx]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (h3 (Finset.mem_erase.2 ⟨hyx, hy⟩))
          · rw [List.take_succ_cons, List.toFinset_cons, Finset.disjoint_insert_right]
            exact ⟨hxi, h4⟩

omit [DecidableEq γ] in
theorem system_sum {a b N : ℕ} {A B : Fin N → Finset γ} (sys : IsSystem a b A B) :
    ∑ i : Fin N, weight (A i) (B i) = (N : ℚ) * (((a + b).choose a : ℕ) : ℚ)⁻¹ := by
  have : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      weight (A i) (B i) = (((a + b).choose a : ℕ) : ℚ)⁻¹ := by
    intro i _
    unfold weight
    rw [sys.cardA, sys.cardB]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- The ground set of a system. -/
def ground {N : ℕ} (A B : Fin N → Finset γ) : Finset γ := Finset.univ.biUnion fun i => A i ∪ B i

theorem subset_ground {N : ℕ} (A B : Fin N → Finset γ) (i : Fin N) :
    A i ⊆ ground A B ∧ B i ⊆ ground A B := by
  have h : A i ∪ B i ⊆ ground A B :=
    Finset.subset_biUnion_of_mem (fun i => A i ∪ B i) (Finset.mem_univ i)
  exact ⟨Finset.subset_union_left.trans h, Finset.subset_union_right.trans h⟩

/-- Bollobas' inequality: a system with parameters `(a, b)` has at most `C(a+b,a)` pairs. -/
theorem bollobas {a b N : ℕ} {A B : Fin N → Finset γ} (sys : IsSystem a b A B) :
    N ≤ (a + b).choose a := by
  have h := (weighted_bollobas A _ (ground A B) Finset.univ B rfl
    (fun i _ => ⟨(subset_ground A B i).1, (subset_ground A B i).2, sys.disj i⟩)
    (fun i _ k _ hik => sys.cross i k hik)).1
  rw [system_sum sys] at h
  have hpos : (0 : ℚ) < (((a + b).choose a : ℕ) : ℚ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have h2 := mul_le_mul_of_nonneg_right h hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at h2
  exact_mod_cast h2

/-- With `C(a+b,a)` pairs some pair occurs in every order of the ground set. -/
theorem occurs {a b N : ℕ} {A B : Fin N → Finset γ} (sys : IsSystem a b A B)
    (hN : N = (a + b).choose a) (l : List γ) (hl : l.Nodup) (hlG : l.toFinset = ground A B) :
    ∃ i, ∃ m, B i ⊆ (l.take m).toFinset ∧ Disjoint (A i) (l.take m).toFinset := by
  have h := (weighted_bollobas A _ (ground A B) Finset.univ B rfl
    (fun i _ => ⟨(subset_ground A B i).1, (subset_ground A B i).2, sys.disj i⟩)
    (fun i _ k _ hik => sys.cross i k hik)).2
  rw [system_sum sys, ← hN] at h
  have hpos : (N : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by rw [hN]; exact (Nat.choose_pos (by omega)).ne')
  obtain ⟨i, _, m, h1, h2⟩ := h (mul_inv_cancel₀ hpos) l hl hlG
  exact ⟨i, m, h1, h2⟩

/-- One exchange, with a set `M` of points that come first. -/
theorem exchange_aux {a b N : ℕ} {A B : Fin N → Finset γ} (sys : IsSystem a b A B)
    (hN : N = (a + b).choose a) (i : Fin N) {p q : γ} (hp : p ∈ A i) (hq : q ∈ B i)
    {M : Finset γ} (hMG : M ⊆ ground A B) (hBM : (B i).erase q ⊆ M) (hqM : q ∉ M)
    (hAM : Disjoint (A i) M) :
    ∃ k, B k ⊆ insert p M ∧ Disjoint (A k) (insert p M) ∧ p ∈ B k ∧ q ∈ A k := by
  have hpM : p ∉ M := Finset.disjoint_left.1 hAM hp
  have hpq : p ≠ q := fun e => Finset.disjoint_left.1 (sys.disj i) hp (e ▸ hq)
  have hBi : B i ⊆ insert q M := fun x hx => by
    by_cases hxq : x = q
    · rw [hxq]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hBM (Finset.mem_erase.2 ⟨hxq, hx⟩))
  let R : Finset γ := ground A B \ insert p (insert q M)
  let l : List γ := M.toList ++ p :: q :: R.toList
  have hlG : l.toFinset = ground A B := by
    ext x
    have h1 := (subset_ground A B i).1 hp
    have h2 := (subset_ground A B i).2 hq
    simp only [l, R, List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_toList,
      Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro (h | rfl | rfl | h)
      · exact hMG h
      · exact h1
      · exact h2
      · exact h.1
    · intro h
      tauto
  have hl : l.Nodup := by
    have hR : ∀ x ∈ R, x ≠ p ∧ x ≠ q ∧ x ∉ M := by
      intro x hx
      have := (Finset.mem_sdiff.1 hx).2
      simpa only [Finset.mem_insert, not_or] using this
    refine List.nodup_append.2 ⟨M.nodup_toList, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, R.nodup_toList⟩⟩
      · rw [List.mem_cons, Finset.mem_toList, not_or]
        exact ⟨hpq, fun h => (hR p h).1 rfl⟩
      · rw [Finset.mem_toList]
        exact fun h => (hR q h).2.1 rfl
    · intro x hx y hy hxy
      subst hxy
      rw [Finset.mem_toList] at hx
      rw [List.mem_cons, List.mem_cons, Finset.mem_toList] at hy
      rcases hy with rfl | rfl | hy
      · exact hpM hx
      · exact hqM hx
      · exact (hR x hy).2.2 hx
  obtain ⟨k, m, h1, h2⟩ := occurs sys hN l hl hlG
  have ht : l.take m = M.toList.take m ++ (p :: q :: R.toList).take (m - M.toList.length) :=
    List.take_append ..
  rw [ht] at h1 h2
  have hsub : (M.toList.take m).toFinset ⊆ M := by
    intro x hx
    exact Finset.mem_toList.1 (List.mem_of_mem_take (List.mem_toFinset.1 hx))
  -- the pair `k` is not the pair `i`, and it separates between `p` and `q`
  have meetA : k ≠ i → ∀ X : Finset γ, B k ⊆ X → ∃ x ∈ A i, x ∈ X ∧ x ∈ B k := by
    intro hki X hX
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (sys.cross i k hki.symm)
    exact ⟨x, hx, hX hx', hx'⟩
  rcases hj : m - M.toList.length with _ | _ | j
  · exfalso
    rw [hj, List.take_zero, List.append_nil] at h1
    have hBk : B k ⊆ M := h1.trans hsub
    have hki : k ≠ i := by
      rintro rfl
      exact hqM (hBk hq)
    obtain ⟨x, hx, hx', _⟩ := meetA hki M hBk
    exact Finset.disjoint_left.1 hAM hx hx'
  · have hall : M.toList.take m = M.toList := List.take_of_length_le (by omega)
    have hX : (M.toList.take m ++ (p :: q :: R.toList).take (0 + 1)).toFinset = insert p M := by
      rw [hall]
      ext x
      simp
    rw [hj, hX] at h1 h2
    have hki : k ≠ i := by
      rintro rfl
      exact Finset.disjoint_left.1 h2 hp (Finset.mem_insert_self _ _)
    refine ⟨k, h1, h2, ?_, ?_⟩
    · obtain ⟨x, hx, hx', hxk⟩ := meetA hki _ h1
      rcases Finset.mem_insert.1 hx' with rfl | hx'
      · exact hxk
      · exact absurd hx' (Finset.disjoint_left.1 hAM hx)
    · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (sys.cross k i hki)
      rcases Finset.mem_insert.1 (hBi hx') with rfl | hx''
      · exact hx
      · exact absurd (Finset.mem_insert_of_mem hx'') (Finset.disjoint_left.1 h2 hx)
  · exfalso
    have hall : M.toList.take m = M.toList := List.take_of_length_le (by omega)
    have hX : insert p (insert q M) ⊆
        (M.toList.take m ++ (p :: q :: R.toList).take (j + 1 + 1)).toFinset := by
      rw [hall]
      intro x hx
      simp only [Finset.mem_insert] at hx
      simp only [List.take_succ_cons, List.mem_toFinset, List.mem_append, List.mem_cons,
        Finset.mem_toList]
      tauto
    rw [hj] at h2
    have h3 := h2.mono_right hX
    have hki : k ≠ i := by
      rintro rfl
      exact Finset.disjoint_left.1 h3 hp (Finset.mem_insert_self _ _)
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (sys.cross k i hki)
    exact Finset.disjoint_left.1 h3 hx (Finset.mem_insert_of_mem (hBi hx'))

/-- One exchange: with `(A i, B i)` also the pair in which `p` and `q` have changed sides belongs
to the system. -/
theorem exchange {a b N : ℕ} {A B : Fin N → Finset γ} (sys : IsSystem a b A B)
    (hN : N = (a + b).choose a) (i : Fin N) {p q : γ} (hp : p ∈ A i) (hq : q ∈ B i) :
    ∃ k, A k = insert q ((A i).erase p) ∧ B k = insert p ((B i).erase q) := by
  have hAi := (subset_ground A B i).1
  have hBi := (subset_ground A B i).2
  have hdis := sys.disj i
  have hpB : p ∉ B i := Finset.disjoint_left.1 hdis hp
  have hqA : q ∉ A i := Finset.disjoint_right.1 hdis hq
  have cA : (insert q ((A i).erase p)).card = a := by
    rw [Finset.card_insert_of_notMem fun h => hqA (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem hp, sys.cardA]
    have := Finset.card_pos.2 ⟨p, hp⟩
    rw [sys.cardA] at this
    omega
  have cB : (insert p ((B i).erase q)).card = b := by
    rw [Finset.card_insert_of_notMem fun h => hpB (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem hq, sys.cardB]
    have := Finset.card_pos.2 ⟨q, hq⟩
    rw [sys.cardB] at this
    omega
  -- only the points of `B i` first
  obtain ⟨k, k1, _, _, _⟩ := exchange_aux sys hN i hp hq (M := (B i).erase q)
    ((Finset.erase_subset _ _).trans hBi) subset_rfl (Finset.notMem_erase _ _)
    (hdis.mono_right (Finset.erase_subset _ _))
  have hBk : B k = insert p ((B i).erase q) :=
    Finset.eq_of_subset_of_card_le k1 (by rw [cB, sys.cardB])
  -- all points outside `A i` except `q` first
  obtain ⟨j, _, j2, _, _⟩ := exchange_aux sys hN i hp hq (M := (ground A B \ A i).erase q)
    ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
    (Finset.erase_subset_erase _ fun x hx =>
      Finset.mem_sdiff.2 ⟨hBi hx, Finset.disjoint_right.1 hdis hx⟩)
    (Finset.notMem_erase _ _)
    (Finset.disjoint_left.2 fun x hx hx' =>
      (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hx')).2 hx)
  have hAj : A j = insert q ((A i).erase p) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [cA, sys.cardA])
    have h1 := Finset.disjoint_left.1 j2 hx
    have h2 := (subset_ground A B j).1 hx
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, not_or, not_and,
      not_not] at h1 ⊢
    by_cases hxq : x = q
    · exact Or.inl hxq
    · exact Or.inr ⟨h1.1, h1.2 hxq h2⟩
  have hkj : j = k := by
    by_contra hne
    refine sys.cross j k hne ?_
    rw [hAj, hBk]
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    simp only [Finset.mem_insert, Finset.mem_erase] at hx hx'
    have hpq : p ≠ q := fun e => hqA (e ▸ hp)
    rcases hx with rfl | ⟨hx1, hx2⟩
    · rcases hx' with hx' | ⟨hx', _⟩
      · exact hpq hx'.symm
      · exact hx' rfl
    · rcases hx' with hx' | ⟨_, hx'⟩
      · exact hx1 hx'
      · exact Finset.disjoint_left.1 hdis hx2 hx'
  exact ⟨k, hkj ▸ hAj, hBk⟩

/-- A system with parameters `(a, b)` and `C(a+b,a)` pairs has equal unions. -/
theorem equal_unions {a b N : ℕ} {A B : Fin N → Finset γ} (sys : IsSystem a b A B)
    (hN : N = (a + b).choose a) (i k : Fin N) : A i ∪ B i = A k ∪ B k := by
  let S := A i ∪ B i
  have hS : S.card = a + b := by
    show (A i ∪ B i).card = a + b
    rw [Finset.card_union_of_disjoint (sys.disj i), sys.cardA, sys.cardB]
  -- every `a`-subset of `S` belongs to a pair with union `S`
  have reach : ∀ (n : ℕ) (T : Finset γ), T ⊆ S → T.card = a → ∀ j, A j ∪ B j = S →
      (T \ A j).card = n → ∃ j', A j' = T ∧ A j' ∪ B j' = S := by
    intro n
    induction n with
    | zero =>
      intro T _ hTc j hj hn
      have h1 : T ⊆ A j := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
      exact ⟨j, (Finset.eq_of_subset_of_card_le h1 (by rw [hTc, sys.cardA])).symm, hj⟩
    | succ n ih =>
      intro T hT hTc j hj hn
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < (T \ A j).card by omega)
      obtain ⟨hqT, hqA⟩ := Finset.mem_sdiff.1 hq
      have hqB : q ∈ B j := by
        have := hT hqT
        rw [← hj] at this
        exact (Finset.mem_union.1 this).resolve_left hqA
      obtain ⟨p, hpA, hpT⟩ : ∃ p ∈ A j, p ∉ T := by
        by_contra hcon
        push Not at hcon
        have h1 : A j = T := Finset.eq_of_subset_of_card_le hcon (by rw [hTc, sys.cardA])
        exact hqA (h1 ▸ hqT)
      obtain ⟨j', h1, h2⟩ := exchange sys hN j hpA hqB
      refine ih T hT hTc j' ?_ ?_
      · rw [← hj, h1, h2]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hxp : x = p
        · subst hxp; simp [hpA]
        · by_cases hxq : x = q
          · subst hxq; simp [hqB]
          · simp [hxp, hxq]
      · have h3 : T \ A j' = (T \ A j).erase q := by
          rw [h1]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          constructor
          · rintro ⟨hx, hx1, hx2⟩
            exact ⟨hx1, hx, hx2 fun e => hpT (e ▸ hx)⟩
          · rintro ⟨hx1, hx, hx2⟩
            exact ⟨hx, hx1, fun _ => hx2⟩
        rw [h3, Finset.card_erase_of_mem hq]
        omega
  have hsub : S.powersetCard a ⊆
      (Finset.univ.filter fun j => A j ∪ B j = S).image A := by
    intro T hT
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hT
    obtain ⟨j, h3, h4⟩ := reach _ T h1 h2 i rfl rfl
    exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, h4⟩, h3⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_powersetCard, hS, ← hN] at hc
  have hall : (Finset.univ.filter fun j => A j ∪ B j = S) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hc)
  have hk : k ∈ Finset.univ.filter fun j => A j ∪ B j = S := by
    rw [hall]; exact Finset.mem_univ k
  exact (Finset.mem_filter.1 hk).2.symm

/-- A system with parameters `(a, b)` and `C(a+b,a)` pairs is the full system on a set `S` of
`a + b` points: every pair is `(T, S \ T)` for an `a`-subset `T` of `S`, different pairs have
different first sets, and every `a`-subset of `S` is the first set of a pair. -/
theorem full_system {a b N : ℕ} {A B : Fin N → Finset γ} (sys : IsSystem a b A B)
    (hN : N = (a + b).choose a) :
    ∃ S : Finset γ, S.card = a + b ∧ (∀ i, A i ⊆ S ∧ B i = S \ A i) ∧ Function.Injective A ∧
      ∀ T, T ⊆ S → T.card = a → ∃ i, A i = T := by
  have hpos : 0 < N := hN ▸ Nat.choose_pos (Nat.le_add_right a b)
  obtain ⟨S, hSdef⟩ : ∃ S : Finset γ, S = A ⟨0, hpos⟩ ∪ B ⟨0, hpos⟩ := ⟨_, rfl⟩
  have hS : S.card = a + b := by
    rw [hSdef, Finset.card_union_of_disjoint (sys.disj _), sys.cardA, sys.cardB]
  have hU : ∀ i, A i ∪ B i = S := fun i => by
    rw [hSdef]
    exact equal_unions sys hN i _
  have hAB : ∀ i, A i ⊆ S ∧ B i = S \ A i := fun i =>
    ⟨by rw [← hU i]; exact Finset.subset_union_left,
      by rw [← hU i, Finset.union_sdiff_cancel_left (sys.disj i)]⟩
  have hinj : Function.Injective A := by
    intro i k h
    by_contra hik
    apply sys.cross i k hik
    rw [(hAB k).2, ← h]
    exact Finset.disjoint_sdiff
  refine ⟨S, hS, hAB, hinj, fun T hT hTc => ?_⟩
  have hsub : Finset.univ.image A ⊆ S.powersetCard a := by
    intro U hU'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hU'
    exact Finset.mem_powersetCard.2 ⟨(hAB i).1, sys.cardA i⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_powersetCard, hS, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin, hN])
  have hT' : T ∈ Finset.univ.image A := by
    rw [heq]
    exact Finset.mem_powersetCard.2 ⟨hT, hTc⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hT'
  exact ⟨i, hi⟩

end Bollobas

/-! ### Upper bounds without a hypothesis -/

/-- A second partner forces `N < C(a+b,a)`. -/
theorem secondPartner_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    SecondPartnerLE a b ((a + b).choose a - 1) := by
  intro n N A B v sys hs
  by_contra hN
  have hmin := min_lt_choose a b
  have h1 : 1 ≤ min a b := le_min ha hb
  have hC : N = (a + b).choose a := le_antisymm (bollobas sys) (by omega)
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨k, hk⟩ := exists_ne v
  have e1 := equal_unions sys hC v k
  rcases hs with ⟨B', hc, hne, hd, hm⟩ | ⟨A', hc, hne, hd, hm⟩
  · have e2 := equal_unions (sys.updateB hc hd hm) hC v k
    rw [Function.update_self, Function.update_of_ne hk] at e2
    exact hne (eq_of_union_eq hd (sys.disj v) (e2.trans e1.symm))
  · have e2 := equal_unions (sys.updateA hc hd hm) hC v k
    rw [Function.update_self, Function.update_of_ne hk] at e2
    have h3 : B v ∪ A' = B v ∪ A v := by
      rw [Finset.union_comm _ A', Finset.union_comm _ (A v)]
      exact e2.trans e1.symm
    exact hne (eq_of_union_eq hd.symm (sys.disj v).symm h3)

/-- The first part of the stability theorem if one of the two sizes is at most 1: a system with
unequal unions has fewer than `C(a+b,a)` pairs. No hypothesis. -/
theorem stability_min_le_one {a b : ℕ} (hab : min a b ≤ 1) : SetPairStability a b := by
  intro n N A B sys hu
  left
  have h1 := bollobas sys
  have h2 : N ≠ (a + b).choose a := by
    intro hN
    obtain ⟨i, k, hik⟩ := hu
    exact hik (equal_unions sys hN i k)
  omega

/-- With a card left over, `C(a+b,a)` values are out of reach. -/
theorem wcap_lt_choose {a b d N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : a + b + 1 ≤ d)
    (hN : (a + b).choose a ≤ N) : ¬ FullBoxInClosure a b d N := by
  have h0 : 0 < (a + b).choose a := Nat.choose_pos (by omega)
  exact wcap_upper_of_secondPartner hb hd (secondPartner_lt ha hb) (by omega)

/-- A leaf has at most `C(a+b,a)` values. -/
theorem leaf_card_le {a b d N : ℕ} {X : Finset (Hand d a)} {Y : Finset (Hand d b)}
    (hL : IsLeaf Disj N X Y) : N ≤ (a + b).choose a := by
  obtain ⟨f, h1, h2, h3⟩ := hL
  choose A hA B hB hAB hf using h3
  have sys : IsSystem a b (fun i => (A i).1) (fun i => (B i).1) := by
    refine ⟨fun i => (A i).2, fun i => (B i).2, fun i => hAB i, fun i k hik hd => hik ?_⟩
    rw [← hf i, h1 _ (hA i) _ (hB i) _ (hB k) (hAB i) hd,
      h2 _ (hB k) _ (hA i) _ (hA k) hd (hAB k), hf k]
  exact bollobas sys

/-! ## The lower bound: a protocol for all hand sizes -/

/-- The hands of `b` cards inside the live cards `K`. -/
def inside {d : ℕ} (b : ℕ) (K : Finset (Fin d)) : Finset (Hand d b) :=
  Finset.univ.filter fun U => U.1 ⊆ K

theorem mem_inside {d b : ℕ} {K : Finset (Fin d)} {U : Hand d b} : U ∈ inside b K ↔ U.1 ⊆ K := by
  simp [inside]

/-- The state of the protocol with the live cards `K`: the trace on `K` of a hand of the first
player has `a - 1` or `a` cards, and every such subset of `K` is a trace. -/
structure Good {d a : ℕ} (K : Finset (Fin d)) (X : Finset (Hand d a)) : Prop where
  big : ∀ A ∈ X, a ≤ (A.1 ∩ K).card + 1
  full : ∀ t ⊆ K, (t.card = a ∨ t.card + 1 = a) → ∃ A ∈ X, A.1 ∩ K = t

theorem trace_le {d a : ℕ} (A : Hand d a) (K : Finset (Fin d)) : (A.1 ∩ K).card ≤ a :=
  (Finset.card_le_card Finset.inter_subset_left).trans A.2.le

/-- The end of the protocol: `a + b` live cards. -/
theorem good_end {a b d N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN1 : 1 ≤ N)
    (hN : N ≤ (a + b).choose a - b) {K : Finset (Fin d)} {X : Finset (Hand d a)}
    (hK : K.card = a + b) (G : Good K X) : InClosure Disj N X (inside b K) := by
  classical
  let F : Finset (Fin d) → Finset (Hand d a) := fun P =>
    X.filter fun A => A.1 ∩ K = P ∨ (A.1 ∩ K).card = a
  have hX : X = (K.powersetCard (a - 1)).biUnion F := by
    ext A
    simp only [Finset.mem_biUnion, F, Finset.mem_filter]
    constructor
    · intro hA
      have h1 := G.big A hA
      have h2 := trace_le A K
      by_cases hc : (A.1 ∩ K).card = a
      · obtain ⟨P, hP⟩ := Finset.exists_subset_card_eq (s := K) (n := a - 1) (by omega)
        exact ⟨P, Finset.mem_powersetCard.2 hP, hA, Or.inr hc⟩
      · exact ⟨A.1 ∩ K, Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, by omega⟩, hA,
          Or.inl rfl⟩
    · rintro ⟨_, _, hA, _⟩
      exact hA
  rw [hX]
  refine InClosure.biUnionLeft _ _ fun P hP => .leaf ?_
  obtain ⟨hPK, hPc⟩ := Finset.mem_powersetCard.1 hP
  have hKP : (K \ P).card = b + 1 := by
    rw [Finset.card_sdiff_of_subset hPK]; omega
  let g : Hand d b → Finset (Fin d) := fun U => if U.1 ⊆ K \ P then ∅ else U.1
  let S : Finset (Finset (Fin d)) :=
    insert ∅ ((K.powersetCard b).filter fun U => ¬ U ⊆ K \ P)
  have hScard : N ≤ S.card := by
    have h0 : (∅ : Finset (Fin d)) ∉ (K.powersetCard b).filter fun U => ¬ U ⊆ K \ P := by
      simp
    have h1 : ((K.powersetCard b).filter fun U => U ⊆ K \ P) = (K \ P).powersetCard b := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨h'.trans Finset.sdiff_subset, h⟩, h'⟩
    have h2 := Finset.card_filter_add_card_filter_not (s := K.powersetCard b) (fun U => U ⊆ K \ P)
    rw [h1, Finset.card_powersetCard, Finset.card_powersetCard, hKP, hK,
      Nat.choose_succ_self_right, ← Nat.choose_symm_add] at h2
    show N ≤ (insert _ _ : Finset _).card
    rw [Finset.card_insert_of_notMem h0]
    omega
  refine leaf_of_value g hN1 ?_ S hScard ?_
  · intro A hA U hU U' hU' h h'
    rw [mem_inside] at hU hU'
    have hA' := (Finset.mem_filter.1 hA).2
    have hdis : ∀ V : Hand d b, V.1 ⊆ K → Disj A V → V.1 ⊆ K \ (A.1 ∩ K) := by
      intro V hV hAV x hx
      refine Finset.mem_sdiff.2 ⟨hV hx, fun hx' => ?_⟩
      exact Finset.disjoint_left.1 hAV (Finset.mem_inter.1 hx').1 hx
    have hs := hdis U hU h
    have hs' := hdis U' hU' h'
    rcases hA' with hA' | hA'
    · rw [hA'] at hs hs'
      simp only [g, hs, hs', ite_true]
    · have hc : (K \ (A.1 ∩ K)).card = b := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
      have e : U = U' := Subtype.ext
        ((Finset.eq_of_subset_of_card_le hs (by rw [hc, U.2])).trans
          (Finset.eq_of_subset_of_card_le hs' (by rw [hc, U'.2])).symm)
      rw [e]
  · intro c hc
    have mk : ∀ t ⊆ K, ∀ A : Hand d a, A.1 ∩ K = t → ∀ U : Hand d b, U.1 ⊆ K \ t → Disj A U := by
      intro t _ A hA U hU
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      have h1 := Finset.mem_sdiff.1 (hU hx')
      exact h1.2 (hA ▸ Finset.mem_inter.2 ⟨hx, h1.1⟩)
    rcases Finset.mem_insert.1 hc with rfl | hc
    · obtain ⟨A, hA, hAP⟩ := G.full P hPK (Or.inr (by omega))
      obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq (s := K \ P) (n := b) (by omega)
      refine ⟨A, Finset.mem_filter.2 ⟨hA, Or.inl hAP⟩, ⟨U, hUc⟩,
        mem_inside.2 (hU.trans Finset.sdiff_subset), mk P hPK A hAP _ hU, ?_⟩
      simp only [g, hU, ite_true]
    · obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
      obtain ⟨hcK, hcc⟩ := Finset.mem_powersetCard.1 hc1
      have ht : (K \ c).card = a := by
        rw [Finset.card_sdiff_of_subset hcK]; omega
      obtain ⟨A, hA, hAc⟩ := G.full (K \ c) Finset.sdiff_subset (Or.inl ht)
      refine ⟨A, Finset.mem_filter.2 ⟨hA, Or.inr (by rw [hAc, ht])⟩, ⟨c, hcc⟩,
        mem_inside.2 hcK, mk _ Finset.sdiff_subset A hAc _ ?_, ?_⟩
      · show c ⊆ K \ (K \ c)
        rw [Finset.sdiff_sdiff_eq_self hcK]
      · simp only [g, hc2, ite_false]

/-- The rounds of the protocol: the first player names `b + 1` live cards, among them no card of
hers if her trace has `a - 1` cards; the second player names one of them that he does not hold;
this card is no longer live. -/
theorem good_closure {a b d N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN1 : 1 ≤ N)
    (hN : N ≤ (a + b).choose a - b) : ∀ (m : ℕ) (K : Finset (Fin d)) (X : Finset (Hand d a)),
    K.card = a + b + m → Good K X → InClosure Disj N X (inside b K) := by
  classical
  intro m
  induction m with
  | zero => exact fun K X hK G => good_end ha hb hN1 hN hK G
  | succ m ih =>
    intro K X hK G
    let F : Finset (Fin d) → Finset (Hand d a) := fun W =>
      X.filter fun A => (A.1 ∩ K).card = a ∨ Disjoint A.1 W
    have hX : X = (K.powersetCard (b + 1)).biUnion F := by
      ext A
      simp only [Finset.mem_biUnion, F, Finset.mem_filter]
      constructor
      · intro hA
        have h1 := G.big A hA
        have h2 := trace_le A K
        by_cases hc : (A.1 ∩ K).card = a
        · obtain ⟨W, hW⟩ := Finset.exists_subset_card_eq (s := K) (n := b + 1) (by omega)
          exact ⟨W, Finset.mem_powersetCard.2 hW, hA, Or.inl hc⟩
        · obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq (s := K \ (A.1 ∩ K)) (n := b + 1)
            (by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega)
          refine ⟨W, Finset.mem_powersetCard.2 ⟨hW.trans Finset.sdiff_subset, hWc⟩, hA,
            Or.inr (Finset.disjoint_left.2 fun x hx hx' => ?_)⟩
          have h3 := Finset.mem_sdiff.1 (hW hx')
          exact h3.2 (Finset.mem_inter.2 ⟨hx, h3.1⟩)
      · rintro ⟨_, _, hA, _⟩
        exact hA
    rw [hX]
    refine InClosure.biUnionLeft _ _ fun W hW => ?_
    obtain ⟨hWK, hWc⟩ := Finset.mem_powersetCard.1 hW
    have hY : inside b K = W.biUnion fun w => inside b (K.erase w) := by
      ext U
      simp only [Finset.mem_biUnion, mem_inside]
      constructor
      · intro hU
        obtain ⟨w, hw, hwU⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show U.1.card < W.card by rw [U.2, hWc]; omega)
        exact ⟨w, hw, Finset.subset_erase.2 ⟨hU, hwU⟩⟩
      · rintro ⟨w, _, hU⟩
        exact hU.trans (Finset.erase_subset _ _)
    rw [hY]
    refine InClosure.biUnionRight _ _ fun w hw => ih _ _ ?_ ⟨?_, ?_⟩
    · rw [Finset.card_erase_of_mem (hWK hw)]; omega
    · intro A hA
      obtain ⟨hA, h⟩ := Finset.mem_filter.1 hA
      rw [Finset.inter_erase]
      rcases h with h | h
      · have := Finset.pred_card_le_card_erase (s := A.1 ∩ K) (a := w)
        omega
      · rw [Finset.erase_eq_of_notMem fun hw' =>
          Finset.disjoint_left.1 h (Finset.mem_inter.1 hw').1 hw]
        exact G.big A hA
    · intro t ht htc
      obtain ⟨htK, hwt⟩ := Finset.subset_erase.1 ht
      rcases htc with htc | htc
      · obtain ⟨A, hA, hAt⟩ := G.full t htK (Or.inl htc)
        refine ⟨A, Finset.mem_filter.2 ⟨hA, Or.inl (by rw [hAt, htc])⟩, ?_⟩
        rw [Finset.inter_erase, hAt, Finset.erase_eq_of_notMem hwt]
      · have hc : (insert w t).card = a := by rw [Finset.card_insert_of_notMem hwt, htc]
        obtain ⟨A, hA, hAt⟩ := G.full (insert w t)
          (Finset.insert_subset (hWK hw) htK) (Or.inl hc)
        refine ⟨A, Finset.mem_filter.2 ⟨hA, Or.inl (by rw [hAt, hc])⟩, ?_⟩
        rw [Finset.inter_erase, hAt, Finset.erase_insert hwt]

/-- The protocol reaches `C(a+b,a) - b` values. -/
theorem wcap_lower_aux {a b d N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : a + b + 1 ≤ d) (hN1 : 1 ≤ N)
    (hN : N ≤ (a + b).choose a - b) : FullBoxInClosure a b d N := by
  classical
  have hY : (Finset.univ : Finset (Hand d b)) =
      (Finset.univ : Finset (Fin d)).biUnion fun z => inside b (Finset.univ.erase z) := by
    ext U
    simp only [Finset.mem_biUnion, mem_inside, Finset.mem_univ, true_and, true_iff]
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show U.1.card < (Finset.univ : Finset (Fin d)).card by
        rw [U.2, Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨z, Finset.subset_erase.2 ⟨Finset.subset_univ _, hz⟩⟩
  unfold FullBoxInClosure
  rw [hY]
  refine InClosure.biUnionRight _ _ fun z _ =>
    good_closure ha hb hN1 hN (d - 1 - a - b) _ _ ?_ ⟨?_, ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]; omega
  · intro A _
    rw [Finset.inter_erase, Finset.inter_univ]
    have := Finset.pred_card_le_card_erase (s := A.1) (a := z)
    rw [A.2] at this
    omega
  · intro t ht htc
    obtain ⟨_, hzt⟩ := Finset.subset_erase.1 ht
    rcases htc with htc | htc
    · refine ⟨⟨t, htc⟩, Finset.mem_univ _, ?_⟩
      rw [Finset.inter_erase, Finset.inter_univ, Finset.erase_eq_of_notMem hzt]
    · refine ⟨⟨insert z t, by rw [Finset.card_insert_of_notMem hzt, htc]⟩, Finset.mem_univ _, ?_⟩
      rw [Finset.inter_erase, Finset.inter_univ, Finset.erase_insert hzt]

/-- Lower bound for the weak capacity, no hypothesis. -/
theorem wcap_lower {a b d N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : a + b + 1 ≤ d) (hN1 : 1 ≤ N)
    (hN : N ≤ (a + b).choose a - min a b) : FullBoxInClosure a b d N := by
  rcases le_total b a with h | h
  · rw [min_eq_right h] at hN
    exact wcap_lower_aux ha hb hd hN1 hN
  · rw [min_eq_left h, Nat.choose_symm_add, Nat.add_comm a b] at hN
    exact (wcap_lower_aux hb ha (by omega) hN1 hN).swap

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

/-- With a card left over the full box is in the closure for `max(a,b)` values. -/
theorem wcap_ge_max {a b d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : a + b + 1 ≤ d) :
    FullBoxInClosure a b d (max a b) := by
  have h := add_le_choose ha hb
  refine wcap_lower ha hb hd (le_max_of_le_left ha) ?_
  rcases le_total a b with h' | h'
  · rw [max_eq_right h', min_eq_left h']; omega
  · rw [max_eq_left h', min_eq_right h']; omega

/-- The weak side of Theorem C: for a deck of more than `2ab` cards the full box is in the closure
for `max(a,b)` values. -/
theorem wcap_ge_max_large {a b d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 2 * a * b < d) :
    FullBoxInClosure a b d (max a b) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  refine wcap_ge_max ha hb ?_
  nlinarith [Nat.zero_le (a * b)]

/-- The exact weak capacity, given the stability theorem for set-pair systems. -/
theorem wcap_exact_of_stability {a b d N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : a + b + 1 ≤ d)
    (hN1 : 1 ≤ N) (h : SetPairStability a b) :
    FullBoxInClosure a b d N ↔ N ≤ (a + b).choose a - min a b :=
  ⟨fun hc => not_lt.1 fun hN => wcap_upper_of_stability hb hd h hN hc,
    fun hN => wcap_lower ha hb hd hN1 hN⟩

/-- The exact weak capacity if one of the hands is a single card, without any hypothesis. -/
theorem wcap_exact_min_one {a b d N : ℕ} (hab : min a b = 1) (hd : a + b + 1 ≤ d) (hN1 : 1 ≤ N) :
    FullBoxInClosure a b d N ↔ N ≤ (a + b).choose a - 1 := by
  have ha : 1 ≤ a := hab ▸ min_le_left a b
  have hb : 1 ≤ b := hab ▸ min_le_right a b
  exact ⟨fun hc => not_lt.1 fun hN =>
      wcap_upper_of_secondPartner hb hd (secondPartner_lt ha hb) hN hc,
    fun hN => wcap_lower ha hb hd hN1 (by rw [hab]; exact hN)⟩

/-- No card left over: the weak capacity is `C(a+b,a)`, without any hypothesis. -/
theorem wcap_no_card_left {a b N : ℕ} (hN1 : 1 ≤ N) :
    FullBoxInClosure a b (a + b) N ↔ N ≤ (a + b).choose a := by
  have mkA : ∀ c : Finset (Fin (a + b)), c.card = b → cᶜ.card = a := by
    intro c hc
    rw [Finset.card_compl, Fintype.card_fin, hc]; omega
  constructor
  · intro hc
    by_contra hN
    obtain ⟨c, _, hcc⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (a + b)))) (n := b) (by simp)
    refine hN (leaf_card_le (box_union_matching (fun X Y hL => absurd (leaf_card_le hL) hN) hc
      ⟨⟨cᶜ, mkA c hcc⟩, Finset.mem_univ _, ⟨c, hcc⟩, Finset.mem_univ _, ?_⟩))
    exact disjoint_compl_left
  · intro hN
    refine .leaf (leaf_of_value (fun U : Hand (a + b) b => U.1) hN1 ?_
      ((Finset.univ : Finset (Fin (a + b))).powersetCard b) ?_ ?_)
    · intro A _ B _ B' _ h h'
      have key : ∀ U : Hand (a + b) b, Disj A U → U.1 = A.1ᶜ := by
        intro U hU
        refine Finset.eq_of_subset_of_card_le
          (fun x hx => Finset.mem_compl.2 (Finset.disjoint_right.1 hU hx)) ?_
        rw [Finset.card_compl, Fintype.card_fin, A.2, U.2]; omega
      rw [key B h, key B' h']
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ← Nat.choose_symm_add]
      exact hN
    · intro c hc
      obtain ⟨_, hcc⟩ := Finset.mem_powersetCard.1 hc
      exact ⟨⟨cᶜ, mkA c hcc⟩, Finset.mem_univ _, ⟨c, hcc⟩, Finset.mem_univ _,
        disjoint_compl_left, rfl⟩

/-- Hands of `a` cards and of one card, at least one card left over: the weak capacity is `a`,
without any hypothesis. -/
theorem wcap_one_card {a d N : ℕ} (ha : 1 ≤ a) (hd : a + 2 ≤ d) (hN1 : 1 ≤ N) :
    FullBoxInClosure a 1 d N ↔ N ≤ a := by
  have hC : (a + 1).choose a - min a 1 = a := by
    rw [Nat.choose_succ_self_right, min_eq_right ha]
    omega
  constructor
  · intro hc
    by_contra hN
    exact wcap_upper_of_secondPartner le_rfl (by omega) (secondPartner_one ha)
      (by rw [hC]; omega) hc
  · intro hN
    exact wcap_lower ha le_rfl (by omega) hN1 (by rw [hC]; exact hN)

/-- Hands of two cards and of one card of a deck of five cards: a bit. -/
theorem weak_bit_2_1_5 : FullBoxInClosure 2 1 5 2 :=
  (wcap_one_card (by omega) (by omega) (by omega)).2 le_rfl

/-- Hands of two cards and of one card of a deck of five cards: no more than two values. -/
theorem no_three_values_2_1_5 : ¬ FullBoxInClosure 2 1 5 3 := fun h =>
  absurd ((wcap_one_card (by omega) (by omega) (by omega)).1 h) (by omega)

end CardBoxes

#print axioms CardBoxes.box_union_matching
#print axioms CardBoxes.InClosure.biUnionLeft
#print axioms CardBoxes.InClosure.biUnionRight
#print axioms CardBoxes.secondPartner_of_stability
#print axioms CardBoxes.leaf_matching
#print axioms CardBoxes.wcap_upper_of_secondPartner
#print axioms CardBoxes.wcap_upper_of_stability
#print axioms CardBoxes.bollobas
#print axioms CardBoxes.equal_unions
#print axioms CardBoxes.full_system
#print axioms CardBoxes.stability_min_le_one
#print axioms CardBoxes.wcap_lt_choose
#print axioms CardBoxes.wcap_lower
#print axioms CardBoxes.wcap_ge_max
#print axioms CardBoxes.wcap_ge_max_large
#print axioms CardBoxes.wcap_exact_of_stability
#print axioms CardBoxes.wcap_exact_min_one
#print axioms CardBoxes.wcap_no_card_left
#print axioms CardBoxes.wcap_one_card
#print axioms CardBoxes.weak_bit_2_1_5
#print axioms CardBoxes.no_three_values_2_1_5

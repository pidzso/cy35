import Mathlib

/-!
Who holds the best card, for `m` players and Eve: if there are at least three players and two of
them hold one card each, the players cannot learn the best card and its owner without telling Eve
that some player is not the owner.
-/

namespace BestCardPlayers

variable {m : ℕ}

/-! ## Deals and boxes -/

/-- A deal of the deck `D`: disjoint hands of the players, `h i` cards for the player `i`. Eve holds
the other cards. -/
structure IsDeal (D : Finset ℕ) (h : Fin m → ℕ) (A : Fin m → Finset ℕ) : Prop where
  sub : ∀ i, A i ⊆ D
  card : ∀ i, (A i).card = h i
  disj : ∀ i j, i ≠ j → Disjoint (A i) (A j)

/-- All cards of the players. -/
def cards (A : Fin m → Finset ℕ) : Finset ℕ := Finset.univ.biUnion A

/-- The hand of Eve. -/
def eve (D : Finset ℕ) (A : Fin m → Finset ℕ) : Finset ℕ := D \ cards A

/-- The best card, the lowest number among the cards of the players. -/
def best (A : Fin m → Finset ℕ) : WithTop ℕ := (cards A).min

/-- The player `j` holds the best card. -/
def Owns (A : Fin m → Finset ℕ) (j : Fin m) : Prop := ∃ z ∈ A j, best A = (z : WithTop ℕ)

/-- A box is a set of hands for each player. This is a deal of the box `X`. -/
def DealOf (D : Finset ℕ) (h : Fin m → ℕ) (X : Fin m → Set (Finset ℕ)) (A : Fin m → Finset ℕ) :
    Prop := IsDeal D h A ∧ ∀ i, A i ∈ X i

/-- The hand `B` of the player `i` is informed: all deals of the box in which `i` holds `B` have
the same best card and the same owner. -/
def Informed (D : Finset ℕ) (h : Fin m → ℕ) (X : Fin m → Set (Finset ℕ)) (i : Fin m)
    (B : Finset ℕ) : Prop :=
  ∀ A A', DealOf D h X A → DealOf D h X A' → A i = B → A' i = B →
    best A = best A' ∧ ∀ j, (Owns A j ↔ Owns A' j)

/-- The box is secure: for every hand of Eve that occurs and every player there is a deal of the
box with this hand of Eve in which this player owns the best card. -/
def Secure (D : Finset ℕ) (h : Fin m → ℕ) (X : Fin m → Set (Finset ℕ)) : Prop :=
  ∀ A, DealOf D h X A → ∀ j, ∃ A', DealOf D h X A' ∧ eve D A' = eve D A ∧ Owns A' j

/-- A good leaf: a secure box in which every hand that occurs is informed. -/
def GoodLeaf (D : Finset ℕ) (h : Fin m → ℕ) (X : Fin m → Set (Finset ℕ)) : Prop :=
  Secure D h X ∧ ∀ A, DealOf D h X A → ∀ i, Informed D h X i (A i)

/-- The least family of boxes that contains the good leaves and is closed under finite unions in
one coordinate. -/
inductive InF (D : Finset ℕ) (h : Fin m → ℕ) : (Fin m → Set (Finset ℕ)) → Prop
  | leaf {X : Fin m → Set (Finset ℕ)} : GoodLeaf D h X → InF D h X
  | step {X : Fin m → Set (Finset ℕ)} (i : Fin m) {k : ℕ} (P : Fin k → Set (Finset ℕ)) :
      X i = ⋃ s, P s → (∀ s, InF D h (Function.update X i (P s))) → InF D h X

/-- The family for silent stops: the mover may stop with the hands in `X0` if the box is secure and
in every deal with such a hand all players are informed. -/
inductive InF' (D : Finset ℕ) (h : Fin m → ℕ) : (Fin m → Set (Finset ℕ)) → Prop
  | leaf {X : Fin m → Set (Finset ℕ)} : GoodLeaf D h X → InF' D h X
  | step {X : Fin m → Set (Finset ℕ)} (i : Fin m) {k : ℕ} (X0 : Set (Finset ℕ))
      (P : Fin k → Set (Finset ℕ)) : Secure D h X → X i = X0 ∪ ⋃ s, P s →
      (∀ s, InF' D h (Function.update X i (P s))) →
      (∀ A, DealOf D h X A → A i ∈ X0 → ∀ j, Informed D h X j (A j)) → InF' D h X

/-- The deck of the type `(h; e)`. -/
def deck (h : Fin m → ℕ) (e : ℕ) : Finset ℕ := Finset.range ((∑ i, h i) + e)

/-- The box of all hands. -/
def allHands (h : Fin m → ℕ) (e : ℕ) : Fin m → Set (Finset ℕ) :=
  fun i => {A | A ⊆ deck h e ∧ A.card = h i}

/-- The type `(h; e)` is solvable with public stops. -/
def Solvable (h : Fin m → ℕ) (e : ℕ) : Prop := InF (deck h e) h (allHands h e)

/-- The box of all hands of the type `(h; e)` is in the family for silent stops. -/
def SilentSolvable (h : Fin m → ℕ) (e : ℕ) : Prop := InF' (deck h e) h (allHands h e)

/-! ## First properties -/

variable {D : Finset ℕ} {h : Fin m → ℕ}

theorem mem_cards {A : Fin m → Finset ℕ} {x : ℕ} : x ∈ cards A ↔ ∃ i, x ∈ A i := by
  simp [cards]

theorem dealOf_update {X : Fin m → Set (Finset ℕ)} {i : Fin m} {P : Set (Finset ℕ)}
    {A : Fin m → Finset ℕ} :
    DealOf D h (Function.update X i P) A ↔ IsDeal D h A ∧ A i ∈ P ∧ ∀ j, j ≠ i → A j ∈ X j := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, by simpa using h2 i, fun j hj => by simpa [hj] using h2 j⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simpa using h2
    · simpa [hj] using h3 j hj

theorem InF.secure {X : Fin m → Set (Finset ℕ)} (hX : InF D h X) : Secure D h X := by
  induction hX with
  | leaf h => exact h.1
  | @step X i k P hP _ ih =>
    intro A hA j
    have h1 := hA.2 i
    rw [hP] at h1
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 h1
    obtain ⟨A', h2, h3⟩ := ih s A (dealOf_update.2 ⟨hA.1, hs, fun j _ => hA.2 j⟩) j
    obtain ⟨h4, h5, h6⟩ := dealOf_update.1 h2
    refine ⟨A', ⟨h4, fun l => ?_⟩, h3⟩
    by_cases hl : l = i
    · rw [hl, hP]; exact Set.mem_iUnion.2 ⟨s, h5⟩
    · exact h6 l hl

theorem InF'.secure {X : Fin m → Set (Finset ℕ)} (hX : InF' D h X) : Secure D h X := by
  cases hX with
  | leaf h => exact h.1
  | step _ _ _ h _ _ _ => exact h

/-- The family for public stops is contained in the family for silent stops. -/
theorem InF.silent {X : Fin m → Set (Finset ℕ)} (hX : InF D h X) : InF' D h X := by
  induction hX with
  | leaf h => exact .leaf h
  | step i P hP hs ih =>
    exact .step i ∅ P (InF.step i P hP hs).secure (by rw [Set.empty_union]; exact hP) ih
      fun _ _ h => absurd h (Set.notMem_empty _)

/-- The player with the card `0` owns the best card, and nobody else does. -/
theorem owns_iff {A : Fin m → Finset ℕ} (h0 : 0 ∈ cards A) (j : Fin m) : Owns A j ↔ 0 ∈ A j := by
  have hb : best A = ((0 : ℕ) : WithTop ℕ) :=
    le_antisymm (Finset.min_le h0) (Finset.le_min fun y _ => WithTop.coe_le_coe.2 (Nat.zero_le y))
  constructor
  · rintro ⟨z, hz, e⟩
    rw [hb] at e
    have e1 : 0 = z := WithTop.coe_inj.1 e
    rwa [e1]
  · exact fun hj => ⟨0, hj, hb⟩

/-! ## Crossed boxes -/

/-- The box has two deals that differ only in the hands of `p` and `q`: `p` holds `0` and `q` holds
`z` in the first one, and the other way round in the second one. -/
def Crossed (D : Finset ℕ) (h : Fin m → ℕ) (p q : Fin m) (X : Fin m → Set (Finset ℕ)) : Prop :=
  ∃ A A' z, DealOf D h X A ∧ DealOf D h X A' ∧ z ≠ 0 ∧ A p = {0} ∧ A q = {z} ∧ A' p = {z} ∧
    A' q = {0} ∧ ∀ j, j ≠ p → j ≠ q → A j = A' j

theorem Crossed.symm {p q : Fin m} {X : Fin m → Set (Finset ℕ)} (hc : Crossed D h p q X) :
    Crossed D h q p X := by
  obtain ⟨A, A', z, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  exact ⟨A', A, z, h2, h1, h3, h7, h6, h5, h4, fun j hj hj' => (h8 j hj' hj).symm⟩

/-- If `p` moves in a crossed box, then the part that contains his other hand `{z}` is crossed. -/
theorem crossed_part {p q : Fin m} (hp : h p = 1) {X : Fin m → Set (Finset ℕ)}
    {P : Set (Finset ℕ)} (hs : Secure D h (Function.update X p P)) {A A' : Fin m → Finset ℕ}
    {z : ℕ} (hA : DealOf D h X A) (hA' : DealOf D h X A') (hz : z ≠ 0) (h1 : A p = {0})
    (h2 : A q = {z}) (h3 : A' p = {z}) (h4 : A' q = {0}) (h5 : ∀ j, j ≠ p → j ≠ q → A j = A' j)
    (hP : A' p ∈ P) : Crossed D h p q (Function.update X p P) := by
  have hd' : DealOf D h (Function.update X p P) A' :=
    dealOf_update.2 ⟨hA'.1, hP, fun j _ => hA'.2 j⟩
  obtain ⟨B, hB, he, ho⟩ := hs A' hd' p
  have h0 : 0 ∈ cards A' := mem_cards.2 ⟨q, by rw [h4]; exact Finset.mem_singleton_self 0⟩
  have h0D : 0 ∈ D := hA'.1.sub q (by rw [h4]; exact Finset.mem_singleton_self 0)
  have h0B : 0 ∈ cards B := by
    by_contra hn
    have h6 : 0 ∈ D \ cards B := Finset.mem_sdiff.2 ⟨h0D, hn⟩
    have h7 : D \ cards B = D \ cards A' := he
    rw [h7] at h6
    exact (Finset.mem_sdiff.1 h6).2 h0
  have hBp : B p = {0} := by
    have h6 := (owns_iff h0B p).1 ho
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 ((hB.1.card p).trans hp)
    rw [hx] at h6 ⊢
    rw [Finset.mem_singleton.1 h6]
  have h0P : A p ∈ P := by
    rw [h1, ← hBp]; exact (dealOf_update.1 hB).2.1
  exact ⟨A, A', z, dealOf_update.2 ⟨hA.1, h0P, fun j _ => hA.2 j⟩, hd', hz, h1, h2, h3, h4, h5⟩

/-- If `p` and `q` hold one card each and there is a third player, no box of the family is
crossed. -/
theorem not_crossed {p q r : Fin m} (hrp : r ≠ p) (hrq : r ≠ q) (hp : h p = 1)
    (hq : h q = 1) {X : Fin m → Set (Finset ℕ)} (hX : InF' D h X) : ¬ Crossed D h p q X := by
  -- the third player is not informed
  have third : ∀ (X : Fin m → Set (Finset ℕ)) (A A' : Fin m → Finset ℕ) (z : ℕ),
      DealOf D h X A → DealOf D h X A' → z ≠ 0 → A p = {0} → A' p = {z} → A' q = {0} →
      A r = A' r → ¬ Informed D h X r (A r) := by
    intro X A A' z h1 h2 hz h3 h4 h5 h6 hi
    have h0 : 0 ∈ cards A := mem_cards.2 ⟨p, by rw [h3]; exact Finset.mem_singleton_self 0⟩
    have h0' : 0 ∈ cards A' := mem_cards.2 ⟨q, by rw [h5]; exact Finset.mem_singleton_self 0⟩
    have h7 := (hi A A' h1 h2 rfl h6.symm).2 p
    rw [owns_iff h0, owns_iff h0', h3, h4, Finset.mem_singleton, Finset.mem_singleton] at h7
    exact hz (h7.1 rfl).symm
  induction hX with
  | leaf hl =>
    rintro ⟨A, A', z, h1, h2, h3, h4, _, h6, h7, h8⟩
    exact third _ A A' z h1 h2 h3 h4 h6 h7 (h8 r hrp hrq) (hl.2 A h1 r)
  | @step X i k X0 P _ hU hP hi ih =>
    rintro ⟨A, A', z, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hr := h8 r hrp hrq
    have m1 := h1.2 i
    have m2 := h2.2 i
    rw [hU] at m1 m2
    rcases m1 with m1 | m1
    · exact third X A A' z h1 h2 h3 h4 h6 h7 hr (hi A h1 m1 r)
    rcases m2 with m2 | m2
    · have h9 := hi A' h2 m2 r
      rw [← hr] at h9
      exact third X A A' z h1 h2 h3 h4 h6 h7 hr h9
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 m1
    obtain ⟨s', hs'⟩ := Set.mem_iUnion.1 m2
    by_cases hip : i = p
    · subst hip
      exact ih s' (crossed_part hp (hP s').secure h1 h2 h3 h4 h5 h6 h7 h8 hs')
    by_cases hiq : i = q
    · subst hiq
      exact ih s (crossed_part hq (hP s).secure h2 h1 h3 h7 h6 h5 h4
        (fun j hj hj' => (h8 j hj' hj).symm) hs).symm
    · refine ih s ⟨A, A', z, dealOf_update.2 ⟨h1.1, hs, fun j _ => h1.2 j⟩,
        dealOf_update.2 ⟨h2.1, ?_, fun j _ => h2.2 j⟩, h3, h4, h5, h6, h7, h8⟩
      rw [← h8 i hip hiq]; exact hs

/-! ## The box of all hands -/

/-- A permutation of the deck carries deals to deals. -/
theorem IsDeal.perm {A : Fin m → Finset ℕ} (hA : IsDeal D h A) (σ : Equiv.Perm ℕ)
    (hσ : ∀ x ∈ D, σ x ∈ D) : IsDeal D h fun i => (A i).image σ where
  sub i y hy := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact hσ x (hA.sub i hx)
  card i := by rw [Finset.card_image_of_injective _ σ.injective, hA.card i]
  disj i j hij := by
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', e⟩ := Finset.mem_image.1 hy'
    rw [σ.injective e] at hx'
    exact Finset.disjoint_left.1 (hA.disj i j hij) hx hx'

theorem swap_mem {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) : ∀ w ∈ D, Equiv.swap x y w ∈ D := by
  intro w hw
  by_cases h1 : w = x
  · rw [h1, Equiv.swap_apply_left]; exact hy
  by_cases h2 : w = y
  · rw [h2, Equiv.swap_apply_right]; exact hx
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hw

/-- There is a deal of every type. -/
theorem exists_deal (h : Fin m → ℕ) (e : ℕ) : ∃ A, IsDeal (deck h e) h A := by
  let f : (Σ i, Fin (h i)) → ℕ := fun x => (finSigmaFinEquiv x : ℕ)
  have hf : Function.Injective f := fun x y hxy => finSigmaFinEquiv.injective (Fin.ext hxy)
  have hg : ∀ i, Function.Injective fun x : Fin (h i) => f ⟨i, x⟩ := fun i x y hxy =>
    eq_of_heq (Sigma.mk.inj (hf hxy)).2
  refine ⟨fun i => Finset.univ.image fun x : Fin (h i) => f ⟨i, x⟩, ?_, ?_, ?_⟩
  · intro i y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy
    have h1 : f ⟨i, x⟩ < ∑ i, h i := (finSigmaFinEquiv (⟨i, x⟩ : Σ i, Fin (h i))).2
    exact Finset.mem_range.2 (by omega)
  · intro i
    rw [Finset.card_image_of_injective _ (hg i), Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', _, h2⟩ := Finset.mem_image.1 hy'
    exact hij (Sigma.mk.inj (hf h2)).1.symm

theorem crossed_all {h : Fin m → ℕ} {e : ℕ} {p q : Fin m} (hpq : p ≠ q) (hp : h p = 1)
    (hq : h q = 1) : Crossed (deck h e) h p q (allHands h e) := by
  obtain ⟨A0, h0⟩ := exists_deal h e
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 ((h0.card p).trans hp)
  have hxD : x ∈ deck h e := h0.sub p (by rw [hx]; exact Finset.mem_singleton_self x)
  have h0D : 0 ∈ deck h e :=
    Finset.mem_range.2 (lt_of_le_of_lt (Nat.zero_le x) (Finset.mem_range.1 hxD))
  have h1 := h0.perm (Equiv.swap x 0) (swap_mem hxD h0D)
  obtain ⟨A, hA, hAp⟩ : ∃ A, IsDeal (deck h e) h A ∧ A p = {0} :=
    ⟨_, h1, by simp [hx]⟩
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 ((hA.card q).trans hq)
  have hzD : z ∈ deck h e := hA.sub q (by rw [hz]; exact Finset.mem_singleton_self z)
  have hz0 : z ≠ 0 := by
    intro hz0
    have h2 := hA.disj p q hpq
    rw [hAp, hz, hz0] at h2
    exact Finset.disjoint_left.1 h2 (Finset.mem_singleton_self 0) (Finset.mem_singleton_self 0)
  have h3 := hA.perm (Equiv.swap 0 z) (swap_mem h0D hzD)
  refine ⟨A, _, z, ⟨hA, fun i => ⟨hA.sub i, hA.card i⟩⟩, ⟨h3, fun i => ⟨h3.sub i, h3.card i⟩⟩, hz0,
    hAp, hz, by simp [hAp], by simp [hz], fun j hjp hjq => ?_⟩
  have h4 := hA.disj j p hjp
  have h5 := hA.disj j q hjq
  rw [hAp, Finset.disjoint_singleton_right] at h4
  rw [hz, Finset.disjoint_singleton_right] at h5
  have h6 : ∀ w ∈ A j, Equiv.swap 0 z w = w := fun w hw =>
    Equiv.swap_apply_of_ne_of_ne (fun e => h4 (e ▸ hw)) fun e => h5 (e ▸ hw)
  ext y
  constructor
  · exact fun hy => Finset.mem_image.2 ⟨y, hy, h6 y hy⟩
  · intro hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    rw [h6 w hw]; exact hw

/-- With at least three players, two of them with one card each, the type is not solvable, for
every number `e ≥ 0` of cards of Eve and also not with silent stops. -/
theorem two_single_cards_unsolvable {h : Fin m → ℕ} {e : ℕ} (hm : 3 ≤ m) {p q : Fin m}
    (hpq : p ≠ q) (hp : h p = 1) (hq : h q = 1) : ¬ SilentSolvable h e ∧ ¬ Solvable h e := by
  obtain ⟨r, hr⟩ : ∃ r, r ∉ ({p, q} : Finset (Fin m)) := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Fin m)) ⊆ {p, q} := fun x _ => hcon x
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  have h1 : ¬ SilentSolvable h e := fun hs =>
    not_crossed hr.1 hr.2 hp hq hs (crossed_all hpq hp hq)
  exact ⟨h1, fun hs => h1 hs.silent⟩

end BestCardPlayers

#print axioms BestCardPlayers.InF.silent
#print axioms BestCardPlayers.not_crossed
#print axioms BestCardPlayers.two_single_cards_unsolvable

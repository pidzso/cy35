import Mathlib

/-!
Who holds the best card: Alice and Bob hold `a` and `b` cards of a ranked deck, Eve holds the
other `e` cards. By public announcements Alice and Bob want to learn the best card that Eve does
not hold and its owner, and Eve must never be able to exclude one of the two owners.

A box is a set `X` of hands of Alice together with a set `Y` of hands of Bob. Solvable types are
described by the least family of boxes that contains the good leaves and is closed under finite
unions in one coordinate.
-/

namespace BestCard

/-! ## Games and boxes -/

/-- The data of a deal that matter: which pairs of hands can be dealt together, what Eve holds,
the best card, and whether Alice or Bob holds it. -/
@[ext]
structure Game (α β ε : Type) where
  deal : α → β → Prop
  eve : α → β → ε
  best : α → β → WithTop ℕ
  alice : α → β → Prop
  bob : α → β → Prop

section General

variable {α β ε α' β' ε' : Type}

/-- The hand `A` of Alice is informed over `Y`: all deals with `A` and a hand in `Y` have the same
best card and the same owner. -/
def InformedA (G : Game α β ε) (Y : Set β) (A : α) : Prop :=
  ∀ B ∈ Y, ∀ B' ∈ Y, G.deal A B → G.deal A B' →
    G.best A B = G.best A B' ∧ (G.alice A B ↔ G.alice A B') ∧ (G.bob A B ↔ G.bob A B')

/-- The hand `B` of Bob is informed over `X`. -/
def InformedB (G : Game α β ε) (X : Set α) (B : β) : Prop :=
  ∀ A ∈ X, ∀ A' ∈ X, G.deal A B → G.deal A' B →
    G.best A B = G.best A' B ∧ (G.alice A B ↔ G.alice A' B) ∧ (G.bob A B ↔ G.bob A' B)

/-- The box is secure: for every hand of Eve that occurs there is a deal of the box with this hand
of Eve in which Alice owns the best card, and one in which Bob owns it. -/
def Secure (G : Game α β ε) (X : Set α) (Y : Set β) : Prop :=
  ∀ A ∈ X, ∀ B ∈ Y, G.deal A B →
    (∃ A' ∈ X, ∃ B' ∈ Y, G.deal A' B' ∧ G.eve A' B' = G.eve A B ∧ G.alice A' B') ∧
    (∃ A' ∈ X, ∃ B' ∈ Y, G.deal A' B' ∧ G.eve A' B' = G.eve A B ∧ G.bob A' B')

/-- A good leaf: a secure box in which every hand is informed. -/
def GoodLeaf (G : Game α β ε) (X : Set α) (Y : Set β) : Prop :=
  Secure G X Y ∧ (∀ A ∈ X, InformedA G Y A) ∧ (∀ B ∈ Y, InformedB G X B)

/-- The least family of boxes that contains the good leaves and is closed under finite unions in
one coordinate, the other coordinate fixed. -/
inductive InF (G : Game α β ε) : Set α → Set β → Prop
  | leaf {X : Set α} {Y : Set β} : GoodLeaf G X Y → InF G X Y
  | alice {k : ℕ} {P : Fin k → Set α} {Y : Set β} : (∀ s, InF G (P s) Y) → InF G (⋃ s, P s) Y
  | bob {k : ℕ} {X : Set α} {Q : Fin k → Set β} : (∀ s, InF G X (Q s)) → InF G X (⋃ s, Q s)

/-- The family for silent stops: a player may also stop with the hands of a set `X0` (or `Y0`), if
the box is secure and in every deal with such a hand both hands are informed. -/
inductive InF' (G : Game α β ε) : Set α → Set β → Prop
  | leaf {X : Set α} {Y : Set β} : GoodLeaf G X Y → InF' G X Y
  | alice {k : ℕ} {X0 : Set α} {P : Fin k → Set α} {Y : Set β} :
      Secure G (X0 ∪ ⋃ s, P s) Y → (∀ s, InF' G (P s) Y) →
      (∀ A ∈ X0, ∀ B ∈ Y, G.deal A B → InformedA G Y A ∧ InformedB G (X0 ∪ ⋃ s, P s) B) →
      InF' G (X0 ∪ ⋃ s, P s) Y
  | bob {k : ℕ} {X : Set α} {Y0 : Set β} {Q : Fin k → Set β} :
      Secure G X (Y0 ∪ ⋃ s, Q s) → (∀ s, InF' G X (Q s)) →
      (∀ A ∈ X, ∀ B ∈ Y0, G.deal A B → InformedA G (Y0 ∪ ⋃ s, Q s) A ∧ InformedB G X B) →
      InF' G X (Y0 ∪ ⋃ s, Q s)

/-! ### First properties -/

/-- The same game with the roles of Alice and Bob exchanged. -/
def Game.swap (G : Game α β ε) : Game β α ε where
  deal B A := G.deal A B
  eve B A := G.eve A B
  best B A := G.best A B
  alice B A := G.bob A B
  bob B A := G.alice A B

theorem Secure.swap {G : Game α β ε} {X : Set α} {Y : Set β} (h : Secure G X Y) :
    Secure G.swap Y X := by
  intro B hB A hA hd
  obtain ⟨⟨A1, h1, B1, h2, h3⟩, ⟨A2, k1, B2, k2, k3⟩⟩ := h A hA B hB hd
  exact ⟨⟨B2, k2, A2, k1, k3⟩, ⟨B1, h2, A1, h1, h3⟩⟩

theorem InformedA.swap {G : Game α β ε} {Y : Set β} {A : α} (h : InformedA G Y A) :
    InformedB G.swap Y A := fun B hB B' hB' h1 h2 =>
  ⟨(h B hB B' hB' h1 h2).1, (h B hB B' hB' h1 h2).2.2, (h B hB B' hB' h1 h2).2.1⟩

theorem InformedB.swap {G : Game α β ε} {X : Set α} {B : β} (h : InformedB G X B) :
    InformedA G.swap X B := fun A hA A' hA' h1 h2 =>
  ⟨(h A hA A' hA' h1 h2).1, (h A hA A' hA' h1 h2).2.2, (h A hA A' hA' h1 h2).2.1⟩

theorem GoodLeaf.swap {G : Game α β ε} {X : Set α} {Y : Set β} (h : GoodLeaf G X Y) :
    GoodLeaf G.swap Y X :=
  ⟨h.1.swap, fun B hB => (h.2.2 B hB).swap, fun A hA => (h.2.1 A hA).swap⟩

theorem InF.swap {G : Game α β ε} {X : Set α} {Y : Set β} (h : InF G X Y) : InF G.swap Y X := by
  induction h with
  | leaf h => exact .leaf h.swap
  | alice _ ih => exact .bob ih
  | bob _ ih => exact .alice ih

theorem InF'.swap {G : Game α β ε} {X : Set α} {Y : Set β} (h : InF' G X Y) :
    InF' G.swap Y X := by
  induction h with
  | leaf h => exact .leaf h.swap
  | alice hs _ hi ih =>
    exact .bob hs.swap ih fun B hB A hA hd => ⟨(hi A hA B hB hd).2.swap, (hi A hA B hB hd).1.swap⟩
  | bob hs _ hi ih =>
    exact .alice hs.swap ih fun B hB A hA hd =>
      ⟨(hi A hA B hB hd).2.swap, (hi A hA B hB hd).1.swap⟩

theorem secure_iUnion_alice {G : Game α β ε} {ι : Type} {P : ι → Set α} {Y : Set β}
    (h : ∀ s, Secure G (P s) Y) : Secure G (⋃ s, P s) Y := by
  intro A hA B hB hd
  obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hA
  obtain ⟨⟨A1, h1, h2⟩, ⟨A2, k1, k2⟩⟩ := h s A hs B hB hd
  exact ⟨⟨A1, Set.mem_iUnion.2 ⟨s, h1⟩, h2⟩, ⟨A2, Set.mem_iUnion.2 ⟨s, k1⟩, k2⟩⟩

/-- All boxes of the first family are secure. -/
theorem InF.secure {G : Game α β ε} {X : Set α} {Y : Set β} (h : InF G X Y) : Secure G X Y := by
  induction h with
  | leaf h => exact h.1
  | alice _ ih => exact secure_iUnion_alice ih
  | bob _ ih => exact (secure_iUnion_alice fun s => (ih s).swap).swap

/-- All boxes of the second family are secure. -/
theorem InF'.secure {G : Game α β ε} {X : Set α} {Y : Set β} (h : InF' G X Y) :
    Secure G X Y := by
  cases h with
  | leaf h => exact h.1
  | alice h _ _ => exact h
  | bob h _ _ => exact h

/-- The family for public stops is contained in the family for silent stops. -/
theorem InF.silent {G : Game α β ε} {X : Set α} {Y : Set β} (h : InF G X Y) : InF' G X Y := by
  induction h with
  | leaf h => exact .leaf h
  | @alice k P Y hP ih =>
    have h1 : Secure G (∅ ∪ ⋃ s, P s) Y := by
      rw [Set.empty_union]; exact (InF.alice hP).secure
    have h2 := InF'.alice h1 ih (fun A hA => absurd hA (Set.notMem_empty A))
    rwa [Set.empty_union] at h2
  | @bob k X Q hQ ih =>
    have h1 : Secure G X (∅ ∪ ⋃ s, Q s) := by
      rw [Set.empty_union]; exact (InF.bob hQ).secure
    have h2 := InF'.bob h1 ih (fun _ _ B hB => absurd hB (Set.notMem_empty B))
    rwa [Set.empty_union] at h2

theorem goodLeaf_of_noDeal {G : Game α β ε} {X : Set α} {Y : Set β}
    (h : ∀ A ∈ X, ∀ B ∈ Y, ¬ G.deal A B) : GoodLeaf G X Y :=
  ⟨fun A hA B hB hd => absurd hd (h A hA B hB),
    fun A hA B hB _ _ hd => absurd hd (h A hA B hB),
    fun B hB A hA _ _ hd => absurd hd (h A hA B hB)⟩

/-- Unions over any finite index set, first coordinate. -/
theorem InF.aliceF {G : Game α β ε} {ι : Type} [Finite ι] {P : ι → Set α} {Y : Set β}
    (h : ∀ i, InF G (P i) Y) : InF G (⋃ i, P i) Y := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have : (⋃ i, P i) = ⋃ s : Fin k, P (e.symm s) := (e.symm.surjective.iUnion_comp P).symm
  rw [this]
  exact .alice fun s => h _

theorem GoodLeaf.congr {G : Game α β ε} {X X' : Set α} {Y Y' : Set β} (h : GoodLeaf G X Y)
    (e : ∀ A B, G.deal A B → (A ∈ X ∧ B ∈ Y ↔ A ∈ X' ∧ B ∈ Y')) : GoodLeaf G X' Y' := by
  obtain ⟨hs, hA, hB⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro A hA B hB hd
    obtain ⟨h1, h2⟩ := (e A B hd).2 ⟨hA, hB⟩
    obtain ⟨⟨A1, a1, B1, b1, d1, r1⟩, ⟨A2, a2, B2, b2, d2, r2⟩⟩ := hs A h1 B h2 hd
    obtain ⟨a1', b1'⟩ := (e A1 B1 d1).1 ⟨a1, b1⟩
    obtain ⟨a2', b2'⟩ := (e A2 B2 d2).1 ⟨a2, b2⟩
    exact ⟨⟨A1, a1', B1, b1', d1, r1⟩, ⟨A2, a2', B2, b2', d2, r2⟩⟩
  · intro A h1 B h2 B' h2' d d'
    obtain ⟨m1, m2⟩ := (e A B d).2 ⟨h1, h2⟩
    obtain ⟨_, m3⟩ := (e A B' d').2 ⟨h1, h2'⟩
    exact hA A m1 B m2 B' m3 d d'
  · intro B h1 A h2 A' h2' d d'
    obtain ⟨m1, m2⟩ := (e A B d).2 ⟨h2, h1⟩
    obtain ⟨m3, _⟩ := (e A' B d').2 ⟨h2', h1⟩
    exact hB B m2 A m1 A' m3 d d'

/-- Whether a box belongs to the family depends only on its deals. -/
theorem InF.congr {G : Game α β ε} {X : Set α} {Y : Set β} (h : InF G X Y) :
    ∀ {X' : Set α} {Y' : Set β}, (∀ A B, G.deal A B → (A ∈ X ∧ B ∈ Y ↔ A ∈ X' ∧ B ∈ Y')) →
      InF G X' Y' := by
  induction h with
  | leaf h => exact fun e => .leaf (h.congr e)
  | @alice k P Y _ ih =>
    intro X' Y' e
    let P' : Option (Fin k) → Set α := fun i =>
      i.elim {A | A ∈ X' ∧ ∀ B ∈ Y', ¬ G.deal A B} fun s => {A | A ∈ X' ∧ A ∈ P s}
    have hX : X' = ⋃ i, P' i := by
      ext A
      constructor
      · intro hA
        by_cases h : ∃ B ∈ Y', G.deal A B
        · obtain ⟨B, hB, hd⟩ := h
          obtain ⟨s, hs⟩ := Set.mem_iUnion.1 ((e A B hd).2 ⟨hA, hB⟩).1
          exact Set.mem_iUnion.2 ⟨some s, hA, hs⟩
        · exact Set.mem_iUnion.2 ⟨none, hA, fun B hB hd => h ⟨B, hB, hd⟩⟩
      · intro hA
        obtain ⟨_ | s, h⟩ := Set.mem_iUnion.1 hA
        · exact h.1
        · exact h.1
    rw [hX]
    refine InF.aliceF fun i => ?_
    cases i with
    | none => exact .leaf (goodLeaf_of_noDeal fun A hA B hB => hA.2 B hB)
    | some s =>
      refine ih s fun A B hd => ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨h1, h2⟩ := (e A B hd).1 ⟨Set.mem_iUnion.2 ⟨s, h.1⟩, h.2⟩
        exact ⟨⟨h1, h.1⟩, h2⟩
      · exact ⟨h.1.2, ((e A B hd).2 ⟨h.1.1, h.2⟩).2⟩
  | @bob k X Q _ ih =>
    intro X' Y' e
    let Q' : Option (Fin k) → Set β := fun i =>
      i.elim {B | B ∈ Y' ∧ ∀ A ∈ X', ¬ G.deal A B} fun s => {B | B ∈ Y' ∧ B ∈ Q s}
    have hY : Y' = ⋃ i, Q' i := by
      ext B
      constructor
      · intro hB
        by_cases h : ∃ A ∈ X', G.deal A B
        · obtain ⟨A, hA, hd⟩ := h
          obtain ⟨s, hs⟩ := Set.mem_iUnion.1 ((e A B hd).2 ⟨hA, hB⟩).2
          exact Set.mem_iUnion.2 ⟨some s, hB, hs⟩
        · exact Set.mem_iUnion.2 ⟨none, hB, fun A hA hd => h ⟨A, hA, hd⟩⟩
      · intro hB
        obtain ⟨_ | s, h⟩ := Set.mem_iUnion.1 hB
        · exact h.1
        · exact h.1
    rw [hY]
    refine (InF.aliceF (G := G.swap) fun i => ?_).swap
    cases i with
    | none => exact .leaf (goodLeaf_of_noDeal fun B hB A hA => hB.2 A hA)
    | some s =>
      refine (ih s fun A B hd => ⟨fun h => ?_, fun h => ?_⟩).swap
      · obtain ⟨h1, h2⟩ := (e A B hd).1 ⟨h.1, Set.mem_iUnion.2 ⟨s, h.2⟩⟩
        exact ⟨h1, h2, h.2⟩
      · exact ⟨((e A B hd).2 ⟨h.1, h.2.1⟩).1, h.2.2⟩

/-- An announcement of Alice: every announcement leads to a box of the family, and every hand
that occurs has an announcement. -/
theorem InF.aliceStep {G : Game α β ε} {ι : Type} [Finite ι] {X : Set α} {Y : Set β}
    (P : ι → Set α) (hP : ∀ i, InF G (P i) Y)
    (hsub : ∀ i, ∀ A ∈ P i, ∀ B ∈ Y, G.deal A B → A ∈ X)
    (hcov : ∀ A ∈ X, ∀ B ∈ Y, G.deal A B → ∃ i, A ∈ P i) : InF G X Y := by
  refine (InF.aliceF hP).congr fun A B hd => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h.1
    exact ⟨hsub i A hi B h.2 hd, h.2⟩
  · exact ⟨Set.mem_iUnion.2 (hcov A h.1 B h.2 hd), h.2⟩

/-- An announcement of Bob. -/
theorem InF.bobStep {G : Game α β ε} {ι : Type} [Finite ι] {X : Set α} {Y : Set β}
    (Q : ι → Set β) (hQ : ∀ i, InF G X (Q i))
    (hsub : ∀ i, ∀ B ∈ Q i, ∀ A ∈ X, G.deal A B → B ∈ Y)
    (hcov : ∀ A ∈ X, ∀ B ∈ Y, G.deal A B → ∃ i, B ∈ Q i) : InF G X Y :=
  (InF.aliceStep (G := G.swap) Q (fun i => (hQ i).swap) hsub fun B hB A hA => hcov A hA B hB).swap

/-- A derivation is carried from one game to another one along maps of the hands. -/
theorem InF.push {G : Game α β ε} {G' : Game α' β' ε'} (f : α' → α) (g : β' → β)
    (VA : α' → Prop) (VB : β' → Prop) (hV : ∀ A B, G'.deal A B → VA A ∧ VB B)
    (hd : ∀ A B, VA A → VB B → (G.deal (f A) (g B) ↔ G'.deal A B))
    (hb : ∀ A B A' B', G'.deal A B → G'.deal A' B' → G'.best A B = G'.best A' B' →
      G.best (f A) (g B) = G.best (f A') (g B'))
    (ho : ∀ A B, G'.deal A B →
      (G.alice (f A) (g B) ↔ G'.alice A B) ∧ (G.bob (f A) (g B) ↔ G'.bob A B))
    (he : ∀ A B A' B', G'.deal A B → G'.deal A' B' → G'.eve A' B' = G'.eve A B →
      G.eve (f A') (g B') = G.eve (f A) (g B))
    {X : Set α'} {Y : Set β'} (h : InF G' X Y) :
    InF G (f '' {A | A ∈ X ∧ VA A}) (g '' {B | B ∈ Y ∧ VB B}) := by
  induction h with
  | leaf h =>
    obtain ⟨hs, hA, hB⟩ := h
    refine .leaf ⟨?_, ?_, ?_⟩
    · rintro _ ⟨A, ⟨hA, vA⟩, rfl⟩ _ ⟨B, ⟨hB, vB⟩, rfl⟩ h
      have h' := (hd A B vA vB).1 h
      obtain ⟨⟨A1, a1, B1, b1, d1, e1, o1⟩, ⟨A2, a2, B2, b2, d2, e2, o2⟩⟩ := hs A hA B hB h'
      have v1 := hV A1 B1 d1
      have v2 := hV A2 B2 d2
      exact ⟨⟨_, ⟨A1, ⟨a1, v1.1⟩, rfl⟩, _, ⟨B1, ⟨b1, v1.2⟩, rfl⟩, (hd _ _ v1.1 v1.2).2 d1,
          he _ _ _ _ h' d1 e1, (ho _ _ d1).1.2 o1⟩,
        ⟨_, ⟨A2, ⟨a2, v2.1⟩, rfl⟩, _, ⟨B2, ⟨b2, v2.2⟩, rfl⟩, (hd _ _ v2.1 v2.2).2 d2,
          he _ _ _ _ h' d2 e2, (ho _ _ d2).2.2 o2⟩⟩
    · rintro _ ⟨A, ⟨hA', vA⟩, rfl⟩ _ ⟨B, ⟨hB, vB⟩, rfl⟩ _ ⟨B', ⟨hB', vB'⟩, rfl⟩ h h'
      have d := (hd A B vA vB).1 h
      have d' := (hd A B' vA vB').1 h'
      obtain ⟨r1, r2, r3⟩ := hA A hA' B hB B' hB' d d'
      exact ⟨hb _ _ _ _ d d' r1, by rw [(ho _ _ d).1, (ho _ _ d').1, r2],
        by rw [(ho _ _ d).2, (ho _ _ d').2, r3]⟩
    · rintro _ ⟨B, ⟨hB', vB⟩, rfl⟩ _ ⟨A, ⟨hA, vA⟩, rfl⟩ _ ⟨A', ⟨hA', vA'⟩, rfl⟩ h h'
      have d := (hd A B vA vB).1 h
      have d' := (hd A' B vA' vB).1 h'
      obtain ⟨r1, r2, r3⟩ := hB B hB' A hA A' hA' d d'
      exact ⟨hb _ _ _ _ d d' r1, by rw [(ho _ _ d).1, (ho _ _ d').1, r2],
        by rw [(ho _ _ d).2, (ho _ _ d').2, r3]⟩
  | @alice k P Y _ ih =>
    have e : f '' {A | A ∈ ⋃ s, P s ∧ VA A} = ⋃ s, f '' {A | A ∈ P s ∧ VA A} := by
      ext A
      constructor
      · rintro ⟨A0, ⟨h1, h2⟩, rfl⟩
        obtain ⟨s, hs⟩ := Set.mem_iUnion.1 h1
        exact Set.mem_iUnion.2 ⟨s, A0, ⟨hs, h2⟩, rfl⟩
      · intro h
        obtain ⟨s, A0, ⟨h1, h2⟩, rfl⟩ := Set.mem_iUnion.1 h
        exact ⟨A0, ⟨Set.mem_iUnion.2 ⟨s, h1⟩, h2⟩, rfl⟩
    rw [e]
    exact .alice ih
  | @bob k X Q _ ih =>
    have e : g '' {B | B ∈ ⋃ s, Q s ∧ VB B} = ⋃ s, g '' {B | B ∈ Q s ∧ VB B} := by
      ext B
      constructor
      · rintro ⟨B0, ⟨h1, h2⟩, rfl⟩
        obtain ⟨s, hs⟩ := Set.mem_iUnion.1 h1
        exact Set.mem_iUnion.2 ⟨s, B0, ⟨hs, h2⟩, rfl⟩
      · intro h
        obtain ⟨s, B0, ⟨h1, h2⟩, rfl⟩ := Set.mem_iUnion.1 h
        exact ⟨B0, ⟨Set.mem_iUnion.2 ⟨s, h1⟩, h2⟩, rfl⟩
    rw [e]
    exact .bob ih

/-- The same with a box whose deals are the images of the deals of the given box. -/
theorem InF.pushTo {G : Game α β ε} {G' : Game α' β' ε'} {X : Set α'} {Y : Set β'}
    (h : InF G' X Y) (f : α' → α) (g : β' → β)
    (VA : α' → Prop) (VB : β' → Prop) (hV : ∀ A B, G'.deal A B → VA A ∧ VB B)
    (hd : ∀ A B, VA A → VB B → (G.deal (f A) (g B) ↔ G'.deal A B))
    (hb : ∀ A B A' B', G'.deal A B → G'.deal A' B' → G'.best A B = G'.best A' B' →
      G.best (f A) (g B) = G.best (f A') (g B'))
    (ho : ∀ A B, G'.deal A B →
      (G.alice (f A) (g B) ↔ G'.alice A B) ∧ (G.bob (f A) (g B) ↔ G'.bob A B))
    (he : ∀ A B A' B', G'.deal A B → G'.deal A' B' → G'.eve A' B' = G'.eve A B →
      G.eve (f A') (g B') = G.eve (f A) (g B))
    {X' : Set α} {Y' : Set β}
    (hto : ∀ A ∈ X', ∀ B ∈ Y', G.deal A B →
      (∃ A0 ∈ X, VA A0 ∧ f A0 = A) ∧ (∃ B0 ∈ Y, VB B0 ∧ g B0 = B))
    (hfrom : ∀ A ∈ X, ∀ B ∈ Y, G'.deal A B → f A ∈ X' ∧ g B ∈ Y') : InF G X' Y' := by
  refine (InF.push f g VA VB hV hd hb ho he h).congr fun A B hAB => ⟨?_, ?_⟩
  · rintro ⟨⟨A0, ⟨h1, h2⟩, rfl⟩, ⟨B0, ⟨h3, h4⟩, rfl⟩⟩
    exact hfrom A0 h1 B0 h3 ((hd _ _ h2 h4).1 hAB)
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨A0, a1, a2, rfl⟩, ⟨B0, b1, b2, rfl⟩⟩ := hto A h1 B h2 hAB
    exact ⟨⟨A0, ⟨a1, a2⟩, rfl⟩, ⟨B0, ⟨b1, b2⟩, rfl⟩⟩

end General

/-! ## Deals of cards -/

/-- The game of the deck `D` in which Alice holds `a` cards, Bob `b` cards and Eve the others. The
least number is the best rank. -/
def cardGame (D : Finset ℕ) (a b : ℕ) : Game (Finset ℕ) (Finset ℕ) (Finset ℕ) where
  deal A B := A ⊆ D ∧ B ⊆ D ∧ Disjoint A B ∧ A.card = a ∧ B.card = b
  eve A B := D \ (A ∪ B)
  best A B := (A ∪ B).min
  alice A B := ∃ z ∈ A, (A ∪ B).min = (z : WithTop ℕ)
  bob A B := ∃ z ∈ B, (A ∪ B).min = (z : WithTop ℕ)

/-- All hands of `a` cards of the deck `D`. -/
def hands (D : Finset ℕ) (a : ℕ) : Set (Finset ℕ) := {A | A ⊆ D ∧ A.card = a}

/-- The type `(a, b, e)` is solvable with public stops: the box of all hands of the deck
`0, ..., a + b + e - 1` is in the family `InF`. -/
def Solvable (a b e : ℕ) : Prop :=
  InF (cardGame (Finset.range (a + b + e)) a b) (hands (Finset.range (a + b + e)) a)
    (hands (Finset.range (a + b + e)) b)

/-- The box of all hands of the type `(a, b, e)` is in the family `InF'` for silent stops. -/
def SilentSolvable (a b e : ℕ) : Prop :=
  InF' (cardGame (Finset.range (a + b + e)) a b) (hands (Finset.range (a + b + e)) a)
    (hands (Finset.range (a + b + e)) b)

theorem Solvable.silent {a b e : ℕ} (h : Solvable a b e) : SilentSolvable a b e := InF.silent h

theorem cardGame_swap (D : Finset ℕ) (a b : ℕ) : (cardGame D a b).swap = cardGame D b a := by
  refine Game.ext ?_ ?_ ?_ ?_ ?_ <;> funext B A
  · exact propext ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h3.symm, h5, h4⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h1, h3.symm, h5, h4⟩⟩
  · show D \ (A ∪ B) = D \ (B ∪ A)
    rw [Finset.union_comm]
  · show (A ∪ B).min = (B ∪ A).min
    rw [Finset.union_comm]
  · show (∃ z ∈ B, (A ∪ B).min = (z : WithTop ℕ)) = (∃ z ∈ B, (B ∪ A).min = (z : WithTop ℕ))
    rw [Finset.union_comm]
  · show (∃ z ∈ A, (A ∪ B).min = (z : WithTop ℕ)) = (∃ z ∈ A, (B ∪ A).min = (z : WithTop ℕ))
    rw [Finset.union_comm]

theorem Solvable.swap {a b e : ℕ} (h : Solvable a b e) : Solvable b a e := by
  have h' := InF.swap h
  rw [cardGame_swap, Nat.add_comm a b] at h'
  exact h'

theorem SilentSolvable.swap {a b e : ℕ} (h : SilentSolvable a b e) : SilentSolvable b a e := by
  have h' := InF'.swap h
  rw [cardGame_swap, Nat.add_comm a b] at h'
  exact h'

theorem min_eq_iff {s : Finset ℕ} {z : ℕ} :
    s.min = (z : WithTop ℕ) ↔ z ∈ s ∧ ∀ y ∈ s, z ≤ y :=
  ⟨fun h => ⟨Finset.mem_of_min h, fun _ hy => Finset.min_le_of_eq hy h⟩,
    fun h => le_antisymm (Finset.min_le h.1)
      (Finset.le_min fun y hy => WithTop.coe_le_coe.2 (h.2 y hy))⟩

theorem owner_iff {S A : Finset ℕ} {z : ℕ} (h : S.min = (z : WithTop ℕ)) :
    (∃ w ∈ A, S.min = (w : WithTop ℕ)) ↔ z ∈ A := by
  constructor
  · rintro ⟨w, hw, e⟩
    rw [h] at e
    have e1 : z = w := WithTop.coe_inj.1 e
    rwa [e1]
  · exact fun hz => ⟨z, hz, h⟩

/-! ### A hand of one card -/

/-- If Bob holds one card: for a hand of Alice in the box, Bob cannot have both the card `0` and
another card. -/
theorem property_P {D : Finset ℕ} {a : ℕ} {X Y : Set (Finset ℕ)}
    (h : InF' (cardGame D a 1) X Y) : ∀ A ∈ X, ∀ B ∈ Y, ∀ B' ∈ Y, (cardGame D a 1).deal A B →
      (cardGame D a 1).deal A B' → 0 ∈ B → 0 ∈ B' := by
  have zero : ∀ A B : Finset ℕ, 0 ∈ A ∪ B → (A ∪ B).min = ((0 : ℕ) : WithTop ℕ) :=
    fun A B h => min_eq_iff.2 ⟨h, fun y _ => Nat.zero_le y⟩
  have inf : ∀ (Y : Set (Finset ℕ)) (A : Finset ℕ), InformedA (cardGame D a 1) Y A →
      ∀ B ∈ Y, ∀ B' ∈ Y, (cardGame D a 1).deal A B → (cardGame D a 1).deal A B' →
        0 ∈ B → 0 ∈ B' := by
    intro Y A hA B hB B' hB' d d' h0
    obtain ⟨h1, _, h3⟩ := hA B hB B' hB' d d'
    have e := zero A B (Finset.mem_union_right _ h0)
    have e' : (A ∪ B').min = ((0 : ℕ) : WithTop ℕ) := h1.symm.trans e
    exact (owner_iff e').1 (h3.1 ((owner_iff e).2 h0))
  induction h with
  | leaf h => exact fun A hA => inf _ A (h.2.1 A hA)
  | alice _ _ hi ih =>
    intro A hA B hB B' hB' d d' h0
    rcases hA with hA | hA
    · exact inf _ A (hi A hA B hB d).1 B hB B' hB' d d' h0
    · obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hA
      exact ih s A hs B hB B' hB' d d' h0
  | bob _ hQ hi ih =>
    intro A hA B hB B' hB' d d' h0
    have hB1 := hB
    have hB1' := hB'
    rcases hB with hB | hB
    · exact inf _ A (hi A hA B hB d).1 B hB1 B' hB1' d d' h0
    rcases hB' with hB' | hB'
    · exact inf _ A (hi A hA B' hB' d').1 B hB1 B' hB1' d d' h0
    obtain ⟨i, hi'⟩ := Set.mem_iUnion.1 hB
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hB'
    by_contra hv
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 d'.2.2.2.2
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 d.2.2.2.2
    have hw0 : w = 0 := by
      rw [hw] at h0
      exact (Finset.mem_singleton.1 h0).symm
    rw [hw0] at hw
    -- a deal with the same hand of Eve in which Alice has the card `0`
    obtain ⟨⟨A1, a1, B1, b1, d1, e1, o1⟩, _⟩ := (hQ i).secure A hA B hi' d
    have e1' : D \ (A1 ∪ B1) = D \ (A ∪ B) := e1
    have hvE : v ∈ D \ (A1 ∪ B1) := by
      rw [e1', hw]
      refine Finset.mem_sdiff.2 ⟨d'.2.1 (Finset.mem_singleton_self v), ?_⟩
      rw [Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨fun h => Finset.disjoint_left.1 d'.2.2.1 h (Finset.mem_singleton_self v),
        fun h => hv (by rw [h]; exact Finset.mem_singleton_self 0)⟩
    have h0U : 0 ∈ A1 ∪ B1 := by
      by_contra h
      have h2 : 0 ∈ D \ (A1 ∪ B1) := Finset.mem_sdiff.2 ⟨d.2.1 h0, h⟩
      rw [e1'] at h2
      exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_union_right _ h0)
    have h0A : 0 ∈ A1 := (owner_iff (zero _ _ h0U)).1 o1
    have hvU := (Finset.mem_sdiff.1 hvE).2
    rw [Finset.mem_union, not_or] at hvU
    -- in this deal Bob may also have `v`
    have d2 : (cardGame D a 1).deal A1 {v} :=
      ⟨d1.1, d'.2.1, Finset.disjoint_singleton_right.2 hvU.1, d1.2.2.2.1, rfl⟩
    obtain ⟨_, ⟨A3, a3, B3, b3, d3, e3, o3⟩⟩ := (hQ j).secure A1 a1 {v} hj d2
    have e3' : D \ (A3 ∪ B3) = D \ (A1 ∪ {v}) := e3
    have h0U3 : 0 ∈ A3 ∪ B3 := by
      by_contra h
      have h2 : 0 ∈ D \ (A3 ∪ B3) := Finset.mem_sdiff.2 ⟨d.2.1 h0, h⟩
      rw [e3'] at h2
      exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_union_left _ h0A)
    have h0B : 0 ∈ B3 := (owner_iff (zero _ _ h0U3)).1 o3
    have hB3 : B3 = B := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 d3.2.2.2.2
      rw [hx] at h0B
      rw [hx, hw, Finset.mem_singleton.1 h0B]
    subst hB3
    exact hv (ih j A hA B3 b3 {v} hj d d' h0)

/-- If Bob holds one card, no type is solvable, not even with silent stops. -/
theorem one_card_bob {a e : ℕ} (he : 1 ≤ e) : ¬ SilentSolvable a 1 e := by
  intro h
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq
    (s := Finset.range (a + 1 + e) \ Finset.range 2) (n := a) (by
      rw [Finset.card_sdiff_of_subset (Finset.range_subset_range.2 (by omega)),
        Finset.card_range, Finset.card_range]
      omega)
  have hAD : A ⊆ Finset.range (a + 1 + e) := hA.trans Finset.sdiff_subset
  have hno : ∀ x < 2, x ∉ A := fun x hx h =>
    (Finset.mem_sdiff.1 (hA h)).2 (Finset.mem_range.2 hx)
  have hd : ∀ x < 2, (cardGame (Finset.range (a + 1 + e)) a 1).deal A {x} := fun x hx =>
    ⟨hAD, Finset.singleton_subset_iff.2 (Finset.mem_range.2 (by omega)),
      Finset.disjoint_singleton_right.2 (hno x hx), hAc, rfl⟩
  have hY : ∀ x < 2, ({x} : Finset ℕ) ∈ hands (Finset.range (a + 1 + e)) 1 := fun x hx =>
    ⟨(hd x hx).2.1, rfl⟩
  have := property_P h A ⟨hAD, hAc⟩ {0} (hY 0 (by omega)) {1} (hY 1 (by omega))
    (hd 0 (by omega)) (hd 1 (by omega)) (Finset.mem_singleton_self 0)
  exact absurd (Finset.mem_singleton.1 this) (by omega)

/-- If one of the players holds one card, the type is not solvable, not even with silent stops. -/
theorem one_card_unsolvable {n e : ℕ} (he : 1 ≤ e) :
    ¬ SilentSolvable n 1 e ∧ ¬ SilentSolvable 1 n e ∧ ¬ Solvable n 1 e ∧ ¬ Solvable 1 n e :=
  ⟨one_card_bob he, fun h => one_card_bob he h.swap, fun h => one_card_bob he h.silent,
    fun h => one_card_bob he h.silent.swap⟩

/-! ### Fewer cards for Eve -/

section Pred

variable {D : Finset ℕ} {z : ℕ} {a b : ℕ}

theorem deal_insert {A B : Finset ℕ} (h : (cardGame D a b).deal A B) :
    (cardGame (insert z D) a b).deal A B :=
  ⟨h.1.trans (Finset.subset_insert z D), h.2.1.trans (Finset.subset_insert z D), h.2.2⟩

theorem deal_of_insert (hz : z ∉ D) {A B A' B' : Finset ℕ} (h : (cardGame D a b).deal A B)
    (h' : (cardGame (insert z D) a b).deal A' B')
    (e : (cardGame (insert z D) a b).eve A' B' = (cardGame (insert z D) a b).eve A B) :
    (cardGame D a b).deal A' B' ∧ (cardGame D a b).eve A' B' = (cardGame D a b).eve A B := by
  have e' : insert z D \ (A' ∪ B') = insert z D \ (A ∪ B) := e
  have hzU : z ∉ A ∪ B := fun h1 => (Finset.mem_union.1 h1).elim (fun h2 => hz (h.1 h2))
    fun h2 => hz (h.2.1 h2)
  have hzU' : z ∉ A' ∪ B' := by
    have : z ∈ insert z D \ (A' ∪ B') := by
      rw [e']; exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_self z D, hzU⟩
    exact (Finset.mem_sdiff.1 this).2
  have hs : ∀ C : Finset ℕ, C ⊆ insert z D → z ∉ C → C ⊆ D := fun C h1 h2 x hx =>
    (Finset.mem_insert.1 (h1 hx)).resolve_left fun h3 => h2 (h3 ▸ hx)
  refine ⟨⟨hs _ h'.1 fun h1 => hzU' (Finset.mem_union_left _ h1),
    hs _ h'.2.1 fun h1 => hzU' (Finset.mem_union_right _ h1), h'.2.2⟩, ?_⟩
  show D \ (A' ∪ B') = D \ (A ∪ B)
  ext x
  have hx := Finset.ext_iff.1 e' x
  simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
  by_cases hxz : x = z
  · subst hxz
    simp [hz]
  · simpa [hxz] using hx

theorem secure_pred (hz : z ∉ D) {X Y : Set (Finset ℕ)}
    (h : Secure (cardGame (insert z D) a b) X Y) :
    Secure (cardGame D a b) (X ∩ {A | A ⊆ D}) (Y ∩ {B | B ⊆ D}) := by
  intro A hA B hB hd
  obtain ⟨⟨A1, a1, B1, b1, d1, e1, o1⟩, ⟨A2, a2, B2, b2, d2, e2, o2⟩⟩ :=
    h A hA.1 B hB.1 (deal_insert hd)
  obtain ⟨d1', e1'⟩ := deal_of_insert hz hd d1 e1
  obtain ⟨d2', e2'⟩ := deal_of_insert hz hd d2 e2
  exact ⟨⟨A1, ⟨a1, d1'.1⟩, B1, ⟨b1, d1'.2.1⟩, d1', e1', o1⟩,
    ⟨A2, ⟨a2, d2'.1⟩, B2, ⟨b2, d2'.2.1⟩, d2', e2', o2⟩⟩

theorem informedA_pred {Y : Set (Finset ℕ)} {A : Finset ℕ}
    (h : InformedA (cardGame (insert z D) a b) Y A) :
    InformedA (cardGame D a b) (Y ∩ {B | B ⊆ D}) A := fun B hB B' hB' d d' =>
  h B hB.1 B' hB'.1 (deal_insert d) (deal_insert d')

theorem informedB_pred {X : Set (Finset ℕ)} {B : Finset ℕ}
    (h : InformedB (cardGame (insert z D) a b) X B) :
    InformedB (cardGame D a b) (X ∩ {A | A ⊆ D}) B := fun A hA A' hA' d d' =>
  h A hA.1 A' hA'.1 (deal_insert d) (deal_insert d')

theorem goodLeaf_pred (hz : z ∉ D) {X Y : Set (Finset ℕ)}
    (h : GoodLeaf (cardGame (insert z D) a b) X Y) :
    GoodLeaf (cardGame D a b) (X ∩ {A | A ⊆ D}) (Y ∩ {B | B ⊆ D}) :=
  ⟨secure_pred hz h.1, fun A hA => informedA_pred (h.2.1 A hA.1),
    fun B hB => informedB_pred (h.2.2 B hB.1)⟩

/-- A card that Eve holds is taken out of the deck. -/
theorem InF.pred (hz : z ∉ D) {X Y : Set (Finset ℕ)} (h : InF (cardGame (insert z D) a b) X Y) :
    InF (cardGame D a b) (X ∩ {A | A ⊆ D}) (Y ∩ {B | B ⊆ D}) := by
  induction h with
  | leaf h => exact .leaf (goodLeaf_pred hz h)
  | alice _ ih => rw [Set.iUnion_inter]; exact .alice ih
  | bob _ ih => rw [Set.iUnion_inter]; exact .bob ih

theorem InF'.pred (hz : z ∉ D) {X Y : Set (Finset ℕ)}
    (h : InF' (cardGame (insert z D) a b) X Y) :
    InF' (cardGame D a b) (X ∩ {A | A ⊆ D}) (Y ∩ {B | B ⊆ D}) := by
  induction h with
  | leaf h => exact .leaf (goodLeaf_pred hz h)
  | alice hs _ hi ih =>
    have hs' := secure_pred hz hs
    rw [Set.union_inter_distrib_right, Set.iUnion_inter] at hs' ⊢
    refine .alice hs' ih fun A hA B hB hd => ?_
    obtain ⟨h1, h2⟩ := hi A hA.1 B hB.1 (deal_insert hd)
    have h2' := informedB_pred h2
    rw [Set.union_inter_distrib_right, Set.iUnion_inter] at h2'
    exact ⟨informedA_pred h1, h2'⟩
  | bob hs _ hi ih =>
    have hs' := secure_pred hz hs
    rw [Set.union_inter_distrib_right, Set.iUnion_inter] at hs' ⊢
    refine .bob hs' ih fun A hA B hB hd => ?_
    obtain ⟨h1, h2⟩ := hi A hA.1 B hB.1 (deal_insert hd)
    have h1' := informedA_pred h1
    rw [Set.union_inter_distrib_right, Set.iUnion_inter] at h1'
    exact ⟨h1', informedB_pred h2⟩

end Pred

theorem hands_inter (n a : ℕ) :
    hands (Finset.range (n + 1)) a ∩ {A | A ⊆ Finset.range n} = hands (Finset.range n) a := by
  ext A
  exact ⟨fun h => ⟨h.2, h.1.2⟩,
    fun h => ⟨⟨h.1.trans (Finset.range_subset_range.2 (Nat.le_succ n)), h.2⟩, h.1⟩⟩

/-- If Eve holds one card less, a solvable type stays solvable. -/
theorem solvable_pred {a b e : ℕ} (h : Solvable a b (e + 1)) : Solvable a b e := by
  unfold Solvable at h ⊢
  rw [← Nat.add_assoc] at h
  have h1 : InF (cardGame (insert (a + b + e) (Finset.range (a + b + e))) a b)
      (hands (Finset.range (a + b + e + 1)) a) (hands (Finset.range (a + b + e + 1)) b) := by
    rw [← Finset.range_add_one]; exact h
  have h2 := h1.pred Finset.notMem_range_self
  rwa [hands_inter, hands_inter] at h2

/-- The same for silent stops. -/
theorem silentSolvable_pred {a b e : ℕ} (h : SilentSolvable a b (e + 1)) :
    SilentSolvable a b e := by
  unfold SilentSolvable at h ⊢
  rw [← Nat.add_assoc] at h
  have h1 : InF' (cardGame (insert (a + b + e) (Finset.range (a + b + e))) a b)
      (hands (Finset.range (a + b + e + 1)) a) (hands (Finset.range (a + b + e + 1)) b) := by
    rw [← Finset.range_add_one]; exact h
  have h2 := h1.pred Finset.notMem_range_self
  rwa [hands_inter, hands_inter] at h2

/-! ## States with a rest deck and a key

The hands of a state are pairs of a rest hand, a set of cards of the rest deck `R`, and the value
of a key that Alice and Bob share. Eve sees the cards of `R` that she holds. -/

/-- The state with the rest deck `R`, in which Alice and Bob hold `a` and `b` cards of `R` and
share a key with values in `K`. -/
def keyGame (R : Finset ℕ) (a b : ℕ) (K : Type) :
    Game (Finset ℕ × K) (Finset ℕ × K) (Finset ℕ) where
  deal A B := (cardGame R a b).deal A.1 B.1 ∧ A.2 = B.2
  eve A B := (cardGame R a b).eve A.1 B.1
  best A B := (cardGame R a b).best A.1 B.1
  alice A B := (cardGame R a b).alice A.1 B.1
  bob A B := (cardGame R a b).bob A.1 B.1

/-- All states with hands of `a`, `b` and `ε` cards of the rest deck, all rest hands allowed, and
a key with `κ` values are solvable. -/
def Sol (a b ε κ : ℕ) : Prop :=
  ∀ (R : Finset ℕ) (K : Type) [Fintype K], R.card = a + b + ε → Fintype.card K = κ →
    InF (keyGame R a b K) Set.univ Set.univ

theorem deal_card {R A B : Finset ℕ} {a b : ℕ} (h : (cardGame R a b).deal A B) :
    (A ∪ B).card = a + b ∧ A ∪ B ⊆ R := by
  refine ⟨?_, Finset.union_subset h.1 h.2.1⟩
  rw [Finset.card_union_of_disjoint h.2.2.1, h.2.2.2.1, h.2.2.2.2]

theorem union_eq_of_eve {R W W' : Finset ℕ} (h : W ⊆ R) (h' : W' ⊆ R) (e : R \ W' = R \ W) :
    W' = W := by
  rw [← Finset.sdiff_sdiff_eq_self h, ← Finset.sdiff_sdiff_eq_self h', e]

/-- The cards of the players can be divided anew with some cards prescribed. -/
theorem exists_deal {R A B SA SB : Finset ℕ} {a b : ℕ} (h : (cardGame R a b).deal A B)
    (hA : SA ⊆ A ∪ B) (hB : SB ⊆ A ∪ B) (hd : Disjoint SA SB) (ca : SA.card ≤ a)
    (cb : SB.card ≤ b) :
    ∃ A' B', (cardGame R a b).deal A' B' ∧ A' ∪ B' = A ∪ B ∧ SA ⊆ A' ∧ SB ⊆ B' := by
  obtain ⟨hW, hWR⟩ := deal_card h
  obtain ⟨A', h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (s := SA) (t := (A ∪ B) \ SB)
    (n := a) (fun x hx => Finset.mem_sdiff.2 ⟨hA hx, Finset.disjoint_left.1 hd hx⟩) ca
    (by rw [Finset.card_sdiff_of_subset hB, hW]; omega)
  have hsub : A' ⊆ A ∪ B := h2.trans Finset.sdiff_subset
  refine ⟨A', (A ∪ B) \ A', ⟨hsub.trans hWR, Finset.sdiff_subset.trans hWR,
    Finset.disjoint_sdiff, h3, ?_⟩, Finset.union_sdiff_of_subset hsub, h1, ?_⟩
  · rw [Finset.card_sdiff_of_subset hsub, hW, h3]; omega
  · intro x hx
    exact Finset.mem_sdiff.2 ⟨hB hx, fun h4 => (Finset.mem_sdiff.1 (h2 h4)).2 hx⟩

/-- A set of cards that is too large for Eve contains a card of the players. -/
theorem exists_live {R L A B : Finset ℕ} {a b : ℕ} (h : (cardGame R a b).deal A B) (hL : L ⊆ R)
    (hc : R.card < L.card + a + b) : ∃ l ∈ L, l ∈ A ∪ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hW, hWR⟩ := deal_card h
  have h1 : L ⊆ R \ (A ∪ B) := fun x hx => Finset.mem_sdiff.2 ⟨hL hx, hcon x hx⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_sdiff_of_subset hWR, hW] at h2
  have h3 := Finset.card_le_card hWR
  omega

/-- A set of lowest cards that is too large for Eve contains the best card. -/
theorem best_mem_low {R L A B : Finset ℕ} {a b z : ℕ} (h : (cardGame R a b).deal A B)
    (hL : L ⊆ R) (hlow : ∀ l ∈ L, ∀ r ∈ R, r ∉ L → l < r) (hc : R.card < L.card + a + b)
    (hz : (A ∪ B).min = (z : WithTop ℕ)) : z ∈ L := by
  obtain ⟨l, hl, hl'⟩ := exists_live h hL hc
  obtain ⟨h1, h2⟩ := min_eq_iff.1 hz
  by_contra hzL
  exact absurd (hlow l hl z ((deal_card h).2 h1) hzL) (not_lt.2 (h2 l hl'))

theorem exists_low (R : Finset ℕ) : ∀ n, n ≤ R.card →
    ∃ L ⊆ R, L.card = n ∧ ∀ l ∈ L, ∀ r ∈ R, r ∉ L → l < r := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅, Finset.empty_subset R, rfl, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨L, hL, hLc, hlow⟩ := ih (by omega)
    have hne : (R \ L).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hL]; omega
    have hx := Finset.mem_sdiff.1 ((R \ L).min'_mem hne)
    refine ⟨insert ((R \ L).min' hne) L, Finset.insert_subset hx.1 hL,
      by rw [Finset.card_insert_of_notMem hx.2, hLc], fun l hl r hr hrL => ?_⟩
    rw [Finset.mem_insert, not_or] at hrL
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact lt_of_le_of_ne ((R \ L).min'_le r (Finset.mem_sdiff.2 ⟨hr, hrL.2⟩)) (Ne.symm hrL.1)
    · exact hlow l hl r hr hrL.2

theorem informedA_of_best {R A B B' : Finset ℕ} {a b z : ℕ} (d : (cardGame R a b).deal A B)
    (d' : (cardGame R a b).deal A B') (h : (A ∪ B).min = (z : WithTop ℕ))
    (h' : (A ∪ B').min = (z : WithTop ℕ)) :
    (cardGame R a b).best A B = (cardGame R a b).best A B' ∧
      ((cardGame R a b).alice A B ↔ (cardGame R a b).alice A B') ∧
      ((cardGame R a b).bob A B ↔ (cardGame R a b).bob A B') := by
  have key : ∀ B, (cardGame R a b).deal A B → (A ∪ B).min = (z : WithTop ℕ) →
      (z ∈ B ↔ z ∉ A) := fun B d h =>
    ⟨fun h1 h2 => Finset.disjoint_left.1 d.2.2.1 h2 h1,
      fun h1 => (Finset.mem_union.1 (Finset.mem_of_min h)).resolve_left h1⟩
  refine ⟨h.trans h'.symm, ?_, ?_⟩
  · exact (owner_iff h).trans (owner_iff h').symm
  · exact (owner_iff h).trans ((key B d h).trans ((key B' d' h').symm.trans (owner_iff h').symm))

theorem informedB_of_best {R A A' B : Finset ℕ} {a b z : ℕ} (d : (cardGame R a b).deal A B)
    (d' : (cardGame R a b).deal A' B) (h : (A ∪ B).min = (z : WithTop ℕ))
    (h' : (A' ∪ B).min = (z : WithTop ℕ)) :
    (cardGame R a b).best A B = (cardGame R a b).best A' B ∧
      ((cardGame R a b).alice A B ↔ (cardGame R a b).alice A' B) ∧
      ((cardGame R a b).bob A B ↔ (cardGame R a b).bob A' B) := by
  have key : ∀ A, (cardGame R a b).deal A B → (A ∪ B).min = (z : WithTop ℕ) →
      (z ∈ A ↔ z ∉ B) := fun A d h =>
    ⟨fun h1 h2 => Finset.disjoint_left.1 d.2.2.1 h1 h2,
      fun h1 => (Finset.mem_union.1 (Finset.mem_of_min h)).resolve_right h1⟩
  refine ⟨h.trans h'.symm, ?_, ?_⟩
  · exact (owner_iff h).trans ((key A d h).trans ((key A' d' h').symm.trans (owner_iff h').symm))
  · exact (owner_iff h).trans (owner_iff h').symm

/-- Used-up cards that are higher than a card of the rest hands do not change the outcome. -/
theorem outcome_add {A B V W : Finset ℕ} {l : ℕ} (hl : l ∈ A ∪ B) (hV : ∀ v ∈ V, l < v)
    (hW : ∀ v ∈ W, l < v) :
    ((A ∪ V) ∪ (B ∪ W)).min = (A ∪ B).min ∧
      ((∃ z ∈ A ∪ V, ((A ∪ V) ∪ (B ∪ W)).min = (z : WithTop ℕ)) ↔
        ∃ z ∈ A, (A ∪ B).min = (z : WithTop ℕ)) ∧
      ((∃ z ∈ B ∪ W, ((A ∪ V) ∪ (B ∪ W)).min = (z : WithTop ℕ)) ↔
        ∃ z ∈ B, (A ∪ B).min = (z : WithTop ℕ)) := by
  obtain ⟨z, hz⟩ := Finset.min_of_mem hl
  obtain ⟨h1, h2⟩ := min_eq_iff.1 hz
  have hzl := h2 l hl
  have e : ((A ∪ V) ∪ (B ∪ W)).min = (z : WithTop ℕ) := by
    refine min_eq_iff.2 ⟨?_, fun y hy => ?_⟩
    · rcases Finset.mem_union.1 h1 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · rcases Finset.mem_union.1 hy with h | h <;> rcases Finset.mem_union.1 h with h | h
      · exact h2 y (Finset.mem_union_left _ h)
      · exact hzl.trans (hV y h).le
      · exact h2 y (Finset.mem_union_right _ h)
      · exact hzl.trans (hW y h).le
  refine ⟨e.trans hz.symm, ?_, ?_⟩
  · rw [owner_iff e, owner_iff hz, Finset.mem_union]
    exact ⟨fun h => h.resolve_right fun h' => absurd (hV z h') (not_lt.2 hzl), Or.inl⟩
  · rw [owner_iff e, owner_iff hz, Finset.mem_union]
    exact ⟨fun h => h.resolve_right fun h' => absurd (hW z h') (not_lt.2 hzl), Or.inl⟩

/-- Security of a state in which only the hands of Bob are restricted. -/
theorem secure_state {R : Finset ℕ} {a b : ℕ} {K : Type} {Y : Set (Finset ℕ)} (ha : 1 ≤ a)
    (hY : ∀ (A B : Finset ℕ) (z : ℕ), (cardGame R a b).deal A B → B ∈ Y → (A ∪ B).min = (z : WithTop ℕ) →
      (∃ A' B', (cardGame R a b).deal A' B' ∧ A' ∪ B' = A ∪ B ∧ z ∈ A' ∧ B' ∈ Y) ∧
      (∃ A' B', (cardGame R a b).deal A' B' ∧ A' ∪ B' = A ∪ B ∧ z ∈ B' ∧ B' ∈ Y)) :
    Secure (keyGame R a b K) Set.univ {B | B.1 ∈ Y} := by
  rintro ⟨A, k⟩ _ ⟨B, k'⟩ hB ⟨hd, _⟩
  have hne : (A ∪ B).Nonempty := by
    have h1 : A.card = a := hd.2.2.2.1
    have h2 : A.Nonempty := by rw [← Finset.card_pos]; omega
    exact h2.mono Finset.subset_union_left
  obtain ⟨z, hz⟩ := Finset.min_of_nonempty hne
  obtain ⟨⟨A1, B1, d1, u1, m1, y1⟩, ⟨A2, B2, d2, u2, m2, y2⟩⟩ := hY A B z hd hB hz
  refine ⟨⟨(A1, k), trivial, (B1, k), y1, ⟨d1, rfl⟩, ?_, ?_⟩,
    ⟨(A2, k), trivial, (B2, k), y2, ⟨d2, rfl⟩, ?_, ?_⟩⟩
  · show R \ (A1 ∪ B1) = R \ (A ∪ B)
    rw [u1]
  · exact ⟨z, m1, by show (A1 ∪ B1).min = _; rw [u1]; exact hz⟩
  · show R \ (A2 ∪ B2) = R \ (A ∪ B)
    rw [u2]
  · exact ⟨z, m2, by show (A2 ∪ B2).min = _; rw [u2]; exact hz⟩

theorem secure_full {R : Finset ℕ} {a b : ℕ} {K : Type} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Secure (keyGame R a b K) Set.univ Set.univ := by
  refine secure_state (Y := Set.univ) ha fun A B z hd _ hz => ?_
  have hzU := Finset.singleton_subset_iff.2 (Finset.mem_of_min hz)
  obtain ⟨A1, B1, d1, u1, m1, _⟩ := exists_deal hd hzU (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) ha (Nat.zero_le _)
  obtain ⟨A2, B2, d2, u2, _, m2⟩ := exists_deal hd (Finset.empty_subset _) hzU
    (Finset.disjoint_empty_left _) (Nat.zero_le _) hb
  exact ⟨⟨A1, B1, d1, u1, Finset.singleton_subset_iff.1 m1, trivial⟩,
    ⟨A2, B2, d2, u2, Finset.singleton_subset_iff.1 m2, trivial⟩⟩

/-- The state in which Bob's rest hand meets the live cards `L` or contains `d` is secure. -/
theorem secure_near {R L : Finset ℕ} {a b d : ℕ} {K : Type} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hL : L ⊆ R) (hlow : ∀ l ∈ L, ∀ r ∈ R, r ∉ L → l < r) (hd : d ∈ R) (hdL : d ∉ L)
    (hc : R.card < L.card + a + b) :
    Secure (keyGame R a b K) Set.univ {B | ∃ x ∈ insert d L, x ∈ B.1} := by
  refine secure_state (Y := {B | ∃ x ∈ insert d L, x ∈ B}) ha fun A B z h _ hz => ?_
  have hzL := best_mem_low h hL hlow hc hz
  have hzU := Finset.singleton_subset_iff.2 (Finset.mem_of_min hz)
  obtain ⟨z', hz', hz'U⟩ : ∃ z' ∈ (insert d L).erase z, z' ∈ A ∪ B := by
    refine exists_live h ((Finset.erase_subset _ _).trans (Finset.insert_subset hd hL)) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hzL), Finset.card_insert_of_notMem hdL]
    omega
  obtain ⟨hne, hz'N⟩ := Finset.mem_erase.1 hz'
  obtain ⟨A1, B1, d1, u1, m1, m1'⟩ := exists_deal h hzU (Finset.singleton_subset_iff.2 hz'U)
    (Finset.disjoint_singleton.2 (Ne.symm hne)) ha hb
  obtain ⟨A2, B2, d2, u2, _, m2⟩ := exists_deal h (Finset.empty_subset _) hzU
    (Finset.disjoint_empty_left _) (Nat.zero_le _) hb
  exact ⟨⟨A1, B1, d1, u1, Finset.singleton_subset_iff.1 m1, z', hz'N,
      Finset.singleton_subset_iff.1 m1'⟩,
    ⟨A2, B2, d2, u2, Finset.singleton_subset_iff.1 m2, z, Finset.mem_insert_of_mem hzL,
      Finset.singleton_subset_iff.1 m2⟩⟩

/-! ### The end -/

/-- Eve holds no card of the rest deck. -/
theorem leaf_end {R : Finset ℕ} {a b : ℕ} {K : Type} {Y : Set (Finset ℕ)} (ha : 1 ≤ a)
    (hR : R.card = a + b) (hs : Secure (keyGame R a b K) Set.univ {B | B.1 ∈ Y}) :
    GoodLeaf (keyGame R a b K) Set.univ {B | B.1 ∈ Y} := by
  have hU : ∀ A B, (cardGame R a b).deal A B → A ∪ B = R := fun A B h =>
    Finset.eq_of_subset_of_card_le (deal_card h).2 (by rw [(deal_card h).1, hR])
  have hne : R.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨z, hz⟩ := Finset.min_of_nonempty hne
  have hm : ∀ A B, (cardGame R a b).deal A B → (A ∪ B).min = (z : WithTop ℕ) :=
    fun A B h => by rw [hU A B h]; exact hz
  refine ⟨hs, ?_, ?_⟩
  · intro A _ B _ B' _ d d'
    exact informedA_of_best d.1 d'.1 (hm _ _ d.1) (hm _ _ d'.1)
  · intro B _ A _ A' _ d d'
    exact informedB_of_best d.1 d'.1 (hm _ _ d.1) (hm _ _ d'.1)

theorem sol_end {a b κ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Sol a b 0 κ := fun _ _ _ hR _ =>
  .leaf (leaf_end (Y := Set.univ) ha (by omega) (secure_full ha hb))

/-! ### The question -/

/-- After Alice has said "I hold all cards of `U` but one", Bob says whether he holds the missing
card. If he does not hold it, Eve has lost a card; if he does, it is a new part of the key. -/
theorem ask_core {R U L : Finset ℕ} {a b ε m : ℕ} {K : Type} {Y : Set (Finset ℕ)}
    (hUR : U ⊆ R) (hUc : U.card = m + 1) (hLR : L ⊆ R) (hLU : ∀ u ∈ U, ∀ l ∈ L, l < u)
    (hLc : ε < L.card) (hR : R.card = a + m + (b + 1) + ε)
    (h1 : InF (keyGame (R \ U) a (b + 1) K) Set.univ {B | B.1 ∈ Y})
    (h2 : InF (keyGame (R \ U) a b (K × {u // u ∈ U})) Set.univ
      {B | B.1 ∪ {B.2.2.1} ∈ Y}) :
    InF (keyGame R (a + m) (b + 1) K) {A | (A.1 ∩ U).card = m} {B | B.1 ∈ Y} := by
  have hLU' : L ⊆ R \ U := fun x hx =>
    Finset.mem_sdiff.2 ⟨hLR hx, fun h => lt_irrefl x (hLU x h x hx)⟩
  have hRU : (R \ U).card = a + b + ε := by
    rw [Finset.card_sdiff_of_subset hUR, hUc]; omega
  have cU : ∀ u ∈ U, (U.erase u).card = m := fun u hu => by
    rw [Finset.card_erase_of_mem hu, hUc]; omega
  -- facts about a deal in which Alice holds all cards of `U` but one
  have miss : ∀ A : Finset ℕ, (A ∩ U).card = m → ∃ u ∈ U, u ∉ A ∧ A ∩ U = U.erase u := by
    intro A hA
    have h3 := Finset.card_sdiff_add_card_inter U A
    rw [Finset.inter_comm U A, hA, hUc] at h3
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (show (U \ A).card = 1 by omega)
    have hu' := Finset.mem_sdiff.1 (hu ▸ Finset.mem_singleton_self u : u ∈ U \ A)
    refine ⟨u, hu'.1, hu'.2, ?_⟩
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hA, cU u hu'.1])
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
    exact Finset.mem_erase.2 ⟨fun e => hu'.2 (e ▸ hx1), hx2⟩
  have rest : ∀ A : Finset ℕ, A ⊆ R → A.card = a + m → (A ∩ U).card = m →
      A \ U ⊆ R \ U ∧ (A \ U).card = a := by
    intro A hA hAc h
    have h3 := Finset.card_sdiff_add_card_inter A U
    exact ⟨Finset.sdiff_subset_sdiff hA subset_rfl, by omega⟩
  have back : ∀ (A : Finset ℕ) (u : ℕ), A ∩ U = U.erase u → A \ U ∪ U.erase u = A := by
    intro A u h
    rw [← h]; exact Finset.sdiff_union_inter A U
  have cup : ∀ A : Finset ℕ, A ⊆ R \ U → ∀ u ∈ U, (A ∪ U.erase u).card = A.card + m := by
    intro A hA u hu
    rw [Finset.card_union_of_disjoint, cU u hu]
    exact Finset.disjoint_left.2 fun x hx hx' =>
      (Finset.mem_sdiff.1 (hA hx)).2 (Finset.mem_of_mem_erase hx')
  have trace : ∀ A : Finset ℕ, A ⊆ R \ U → ∀ u, (A ∪ U.erase u) ∩ U = U.erase u := by
    intro A hA u
    ext x
    have h3 := fun h : x ∈ A => (Finset.mem_sdiff.1 (hA h)).2
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
    tauto
  refine InF.bobStep (fun i : Bool => {B | B.1 ∈ Y ∧ (Disjoint B.1 U ↔ i = true)}) ?_
    (fun _ B hB _ _ _ => hB.1)
    (fun _ _ B hB _ => ⟨decide (Disjoint B.1 U), hB, by simp⟩)
  rintro (_ | _)
  · -- Bob holds the missing card
    refine h2.pushTo (fun A => (A.1 ∪ U.erase A.2.2.1, A.2.1)) (fun B => (B.1 ∪ {B.2.2.1}, B.2.1))
      (fun A => A.1 ⊆ R \ U ∧ A.1.card = a) (fun B => B.1 ⊆ R \ U ∧ B.1.card = b)
      (fun A B h => ⟨⟨h.1.1, h.1.2.2.2.1⟩, ⟨h.1.2.1, h.1.2.2.2.2⟩⟩) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, k, u, hu⟩ ⟨B, k', u', hu'⟩ ⟨hA, hAc⟩ ⟨hB, hBc⟩
      constructor
      · rintro ⟨⟨_, _, h3, _, _⟩, h4⟩
        have e1 : k = k' := h4
        have e2 : u' = u := by
          by_contra hne
          exact Finset.disjoint_left.1 h3
            (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hu'⟩))
            (Finset.mem_union_right _ (Finset.mem_singleton_self u'))
        subst e1 e2
        exact ⟨⟨hA, hB, (h3.mono_left Finset.subset_union_left).mono_right
          Finset.subset_union_left, hAc, hBc⟩, rfl⟩
      · rintro ⟨⟨_, _, h3, _, _⟩, h4⟩
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h4
        have f1 : k = k' := e1
        have f2 : u = u' := congrArg Subtype.val e2
        subst f1 f2
        refine ⟨⟨Finset.union_subset (hA.trans Finset.sdiff_subset)
          ((Finset.erase_subset _ _).trans hUR), Finset.union_subset (hB.trans Finset.sdiff_subset)
          (Finset.singleton_subset_iff.2 (hUR hu)), Finset.disjoint_left.2 fun x hx hx' => ?_,
          ?_, ?_⟩, rfl⟩
        · have h5 := fun h : x ∈ A => (Finset.mem_sdiff.1 (hA h)).2
          have h6 := fun h : x ∈ B => (Finset.mem_sdiff.1 (hB h)).2
          have h7 := @Finset.disjoint_left.1 h3 x
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx hx'
          rcases hx with hx | hx <;> rcases hx' with hx' | hx'
          · exact h7 hx hx'
          · exact h5 hx (hx' ▸ hu)
          · exact h6 hx' hx.2
          · exact hx.1 hx'
        · exact (cup A hA u hu).trans (by rw [show A.card = a from hAc])
        · show (B ∪ {u}).card = b + 1
          rw [Finset.card_union_of_disjoint, show B.card = b from hBc, Finset.card_singleton]
          exact Finset.disjoint_singleton_right.2 fun h => (Finset.mem_sdiff.1 (hB h)).2 hu
    · rintro ⟨A, k, u, hu⟩ ⟨B, k', u', hu'⟩ ⟨A1, k1, u1, hu1⟩ ⟨B1, k1', u1', hu1'⟩ d d1 e
      obtain ⟨l, hl, hl'⟩ := exists_live d.1 hLU' (by omega)
      obtain ⟨l1, hl1, hl1'⟩ := exists_live d1.1 hLU' (by omega)
      have e3 := (outcome_add (V := U.erase u) (W := {u'}) hl'
        (fun v hv => hLU v (Finset.mem_of_mem_erase hv) l hl)
        (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact hLU u' hu' l hl)).1
      have e4 := (outcome_add (V := U.erase u1) (W := {u1'}) hl1'
        (fun v hv => hLU v (Finset.mem_of_mem_erase hv) l1 hl1)
        (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact hLU u1' hu1' l1 hl1)).1
      exact e3.trans (Eq.trans e e4.symm)
    · rintro ⟨A, k, u, hu⟩ ⟨B, k', u', hu'⟩ d
      obtain ⟨l, hl, hl'⟩ := exists_live d.1 hLU' (by omega)
      exact (outcome_add (V := U.erase u) (W := {u'}) hl'
        (fun v hv => hLU v (Finset.mem_of_mem_erase hv) l hl)
        (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact hLU u' hu' l hl)).2
    · rintro ⟨A, k, u, hu⟩ ⟨B, k', u', hu'⟩ ⟨A1, k1, u1, hu1⟩ ⟨B1, k1', u1', hu1'⟩ d d1 e
      have e2 : u = u' := congrArg Subtype.val (Prod.ext_iff.1 d.2).2
      have e2' : u1 = u1' := congrArg Subtype.val (Prod.ext_iff.1 d1.2).2
      subst e2 e2'
      have e3 : (R \ U) \ (A1 ∪ B1) = (R \ U) \ (A ∪ B) := e
      have e4 := union_eq_of_eve (deal_card d.1).2 (deal_card d1.1).2 e3
      have e5 : ∀ (C D : Finset ℕ) (v : ℕ), v ∈ U →
          (C ∪ U.erase v) ∪ (D ∪ {v}) = (C ∪ D) ∪ U := by
        intro C D v hv
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        by_cases hx : x = v
        · subst hx; simp [hv]
        · tauto
      show R \ ((A1 ∪ U.erase u1) ∪ (B1 ∪ {u1})) = R \ ((A ∪ U.erase u) ∪ (B ∪ {u}))
      rw [e5 _ _ _ hu, e5 _ _ _ hu1]
      exact congrArg (fun W => R \ (W ∪ U)) e4
    · rintro ⟨A, k⟩ hA ⟨B, k'⟩ ⟨hBY, hBU⟩ ⟨hd, hk⟩
      obtain ⟨u, hu, huA, hAU⟩ := miss A hA
      obtain ⟨w, hwB, hwU⟩ := Finset.not_disjoint_iff.1
        (fun h : Disjoint B U => Bool.false_ne_true (hBU.1 h))
      have only : ∀ x ∈ B, x ∈ U → x = u := by
        intro x hx hxU
        by_contra hne
        have : x ∈ A ∩ U := by rw [hAU]; exact Finset.mem_erase.2 ⟨hne, hxU⟩
        exact Finset.disjoint_left.1 hd.2.2.1 (Finset.mem_inter.1 this).1 hx
      have huB : u ∈ B := only w hwB hwU ▸ hwB
      have hB1 : B \ U ∪ {u} = B := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (h | rfl)
          · exact h.1
          · exact huB
        · intro h
          by_cases hxU : x ∈ U
          · exact Or.inr (only x h hxU)
          · exact Or.inl ⟨h, hxU⟩
      have hB2 : B \ U ⊆ R \ U := Finset.sdiff_subset_sdiff hd.2.1 subset_rfl
      refine ⟨⟨(A \ U, k, ⟨u, hu⟩), trivial, rest A hd.1 hd.2.2.2.1 hA,
        Prod.ext (back A u hAU) rfl⟩, ⟨(B \ U, k', ⟨u, hu⟩), ?_, ⟨hB2, ?_⟩, Prod.ext hB1 rfl⟩⟩
      · show B \ U ∪ {u} ∈ Y
        rw [hB1]; exact hBY
      · have h5 : (B \ U ∪ {u}).card = (B \ U).card + 1 := by
          rw [Finset.card_union_of_disjoint, Finset.card_singleton]
          exact Finset.disjoint_singleton_right.2 fun h => (Finset.mem_sdiff.1 h).2 hu
        have h6 : B.card = b + 1 := hd.2.2.2.2
        rw [hB1] at h5
        show (B \ U).card = b
        omega
    · rintro ⟨A, k, u, hu⟩ _ ⟨B, k', u', hu'⟩ hB d
      refine ⟨?_, hB, ?_⟩
      · show ((A ∪ U.erase u) ∩ U).card = m
        rw [trace A d.1.1, cU u hu]
      · exact ⟨fun h => absurd hu' (Finset.disjoint_left.1 h
          (Finset.mem_union_right _ (Finset.mem_singleton_self u'))),
          fun h => absurd h Bool.false_ne_true⟩
  · -- Eve holds the missing card; Alice may name it
    refine InF.aliceStep (fun u : {u // u ∈ U} => {A | A.1 ∩ U = U.erase u.1}) ?_
      (fun u A hA _ _ _ => by show (A.1 ∩ U).card = m; rw [hA]; exact cU u.1 u.2)
      (fun A hA _ _ _ => by
        obtain ⟨u, hu, _, h⟩ := miss A.1 hA
        exact ⟨⟨u, hu⟩, h⟩)
    rintro ⟨u, hu⟩
    refine h1.pushTo (fun A => (A.1 ∪ U.erase u, A.2)) (fun B => B)
      (fun A => A.1 ⊆ R \ U ∧ A.1.card = a) (fun B => B.1 ⊆ R \ U ∧ B.1.card = b + 1)
      (fun A B h => ⟨⟨h.1.1, h.1.2.2.2.1⟩, ⟨h.1.2.1, h.1.2.2.2.2⟩⟩) ?_ ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, k⟩ ⟨B, k'⟩ ⟨hA, hAc⟩ ⟨hB, hBc⟩
      constructor
      · rintro ⟨⟨_, _, h3, _, _⟩, h4⟩
        exact ⟨⟨hA, hB, h3.mono_left Finset.subset_union_left, hAc, hBc⟩, h4⟩
      · rintro ⟨⟨_, _, h3, _, _⟩, h4⟩
        refine ⟨⟨Finset.union_subset (hA.trans Finset.sdiff_subset)
          ((Finset.erase_subset _ _).trans hUR), hB.trans Finset.sdiff_subset,
          Finset.disjoint_left.2 fun x hx hx' => ?_, ?_, hBc⟩, h4⟩
        · rcases Finset.mem_union.1 hx with hx | hx
          · exact Finset.disjoint_left.1 h3 hx hx'
          · exact (Finset.mem_sdiff.1 (hB hx')).2 (Finset.mem_of_mem_erase hx)
        · exact (cup A hA u hu).trans (by rw [show A.card = a from hAc])
    · rintro ⟨A, k⟩ ⟨B, k'⟩ ⟨A1, k1⟩ ⟨B1, k1'⟩ d d1 e
      obtain ⟨l, hl, hl'⟩ := exists_live d.1 hLU' (by omega)
      obtain ⟨l1, hl1, hl1'⟩ := exists_live d1.1 hLU' (by omega)
      have e3 := (outcome_add (V := U.erase u) (W := ∅) hl'
        (fun v hv => hLU v (Finset.mem_of_mem_erase hv) l hl) (by simp)).1
      have e4 := (outcome_add (V := U.erase u) (W := ∅) hl1'
        (fun v hv => hLU v (Finset.mem_of_mem_erase hv) l1 hl1) (by simp)).1
      rw [Finset.union_empty] at e3 e4
      exact e3.trans (Eq.trans e e4.symm)
    · rintro ⟨A, k⟩ ⟨B, k'⟩ d
      obtain ⟨l, hl, hl'⟩ := exists_live d.1 hLU' (by omega)
      have e3 := (outcome_add (V := U.erase u) (W := ∅) hl'
        (fun v hv => hLU v (Finset.mem_of_mem_erase hv) l hl) (by simp)).2
      rw [Finset.union_empty] at e3
      exact e3
    · rintro ⟨A, k⟩ ⟨B, k'⟩ ⟨A1, k1⟩ ⟨B1, k1'⟩ d d1 e
      have e3 : (R \ U) \ (A1 ∪ B1) = (R \ U) \ (A ∪ B) := e
      have e4 := union_eq_of_eve (deal_card d.1).2 (deal_card d1.1).2 e3
      show R \ ((A1 ∪ U.erase u) ∪ B1) = R \ ((A ∪ U.erase u) ∪ B)
      rw [Finset.union_right_comm A1, Finset.union_right_comm A, e4]
    · rintro ⟨A, k⟩ hA ⟨B, k'⟩ ⟨hBY, hBU⟩ ⟨hd, hk⟩
      have hA' : A ∩ U = U.erase u := hA
      exact ⟨⟨(A \ U, k), trivial, rest A hd.1 hd.2.2.2.1 (by rw [hA', cU u hu]),
          Prod.ext (back A u hA') rfl⟩,
        ⟨(B, k'), hBY, ⟨Finset.subset_sdiff.2 ⟨hd.2.1, hBU.2 rfl⟩, hd.2.2.2.2⟩, rfl⟩⟩
    · rintro ⟨A, k⟩ _ ⟨B, k'⟩ hB d
      exact ⟨trace A d.1.1 u, hB, fun _ => rfl, fun _ => (Finset.subset_sdiff.1 d.1.2.1).2⟩

/-! ### The mask -/

/-- A sum of a class and a key: for a known key it determines the class, and for every class every
value occurs. -/
theorem latin {S : Finset (WithTop ℕ)} {K : Type} [Fintype K] (hS : S.card ≤ Fintype.card K)
    (h0 : 0 < S.card) :
    ∃ op : WithTop ℕ → K → K, (∀ i ∈ S, ∀ j ∈ S, ∀ k, op i k = op j k → i = j) ∧
      (∀ j s, ∃ k, op j k = s) ∧ (∀ j k k', op j k = op j k' → k = k') := by
  classical
  have : NeZero (Fintype.card K) := ⟨by omega⟩
  let e := Fintype.equivFin K
  obtain ⟨i⟩ : Nonempty (S ↪ Fin (Fintype.card K)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS)
  let φ : WithTop ℕ → Fin (Fintype.card K) := fun j => if h : j ∈ S then i ⟨j, h⟩ else 0
  have hφ : ∀ j (h : j ∈ S), φ j = i ⟨j, h⟩ := fun j h => dite_eq_left h
  refine ⟨fun j k => e.symm (φ j + e k), ?_, ?_, ?_⟩
  · intro a ha b hb k h
    have h1 := add_right_cancel (e.symm.injective h)
    rw [hφ a ha, hφ b hb] at h1
    exact congrArg Subtype.val (i.injective h1)
  · intro j s
    exact ⟨e.symm (e s - φ j), by simp⟩
  · intro j k k' h
    exact e.injective (add_left_cancel (e.symm.injective h))

/-- The mask. Alice announces the sum of the key and the class of her hand (her lowest card in the
set `T` of lowest cards, if there is one). Bob names the best card, or he says that Eve holds
`T`. -/
theorem mask {R T : Finset ℕ} {a b : ℕ} {K : Type} [Fintype K]
    (hlow : ∀ t ∈ T, ∀ r ∈ R, r ∉ T → t < r) (hc : T.card + 1 ≤ Fintype.card K)
    {X Y : Set (Finset ℕ)} (hsec : Secure (keyGame R a b K) {A | A.1 ∈ X} {B | B.1 ∈ Y})
    (h : InF (keyGame (R \ T) a b Unit) {A | A.1 ∈ X} {B | B.1 ∈ Y}) :
    InF (keyGame R a b K) {A | A.1 ∈ X} {B | B.1 ∈ Y} := by
  let cls : Finset ℕ → WithTop ℕ := fun A => (A ∩ T).min
  let S : Finset (WithTop ℕ) := insert ⊤ (T.image fun t : ℕ => (t : WithTop ℕ))
  have hclsS : ∀ A, cls A ∈ S := by
    intro A
    rcases (A ∩ T).eq_empty_or_nonempty with h0 | h0
    · have : cls A = ⊤ := by show (A ∩ T).min = ⊤; rw [h0]; rfl
      rw [this]; exact Finset.mem_insert_self _ _
    · obtain ⟨z, hz⟩ := Finset.min_of_nonempty h0
      have : cls A = z := hz
      rw [this]
      exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_inter.1 (Finset.mem_of_min hz)).2)
  have hinf : ∀ A B, cls A ⊓ cls B = cls (A ∪ B) := by
    intro A B
    show (A ∩ T).min ⊓ (B ∩ T).min = ((A ∪ B) ∩ T).min
    rw [Finset.union_inter_distrib_right]
    exact Finset.inf_union.symm
  have hScard : S.card ≤ Fintype.card K :=
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)).trans hc
  obtain ⟨op, op1, op2, op3⟩ := latin hScard (Finset.card_pos.2 ⟨⊤, Finset.mem_insert_self _ _⟩)
  refine InF.aliceStep (fun s : K => {A | A.1 ∈ X ∧ op (cls A.1) A.2 = s}) (fun s => ?_)
    (fun s A hA _ _ _ => hA.1) (fun A hA _ _ _ => ⟨_, hA, rfl⟩)
  refine InF.bobStep
    (fun v : S => {B | B.1 ∈ Y ∧ ∀ j ∈ S, op j B.2 = s → j ⊓ cls B.1 = v.1}) (fun v => ?_)
    (fun v B hB _ _ _ => hB.1) ?_
  swap
  · rintro A hA B hB ⟨_, hk⟩
    refine ⟨⟨cls A.1 ⊓ cls B.1, by rw [hinf]; exact hclsS _⟩, hB, fun j hj h => ?_⟩
    have : j = cls A.1 := op1 j hj _ (hclsS _) B.2 (by rw [h, ← hk]; exact hA.2.symm)
    rw [this]
  obtain ⟨v, hv⟩ := v
  have hcls : ∀ A B : Finset ℕ × K, op (cls A.1) A.2 = s →
      (∀ j ∈ S, op j B.2 = s → j ⊓ cls B.1 = v) → A.2 = B.2 → cls A.1 ⊓ cls B.1 = v :=
    fun A B h1 h2 hk => h2 _ (hclsS _) (by rw [← hk]; exact h1)
  by_cases htop : v = ⊤
  · -- Eve holds `T`
    subst htop
    obtain ⟨k0, hk0⟩ := op2 ⊤ s
    have hdis : ∀ C, cls C = ⊤ ↔ Disjoint C T := by
      intro C
      show (C ∩ T).min = ⊤ ↔ _
      rw [Finset.min_eq_top, Finset.disjoint_iff_inter_eq_empty]
    refine h.pushTo (fun A => (A.1, k0)) (fun B => (B.1, k0)) (fun A => A.1 ⊆ R \ T)
      (fun B => B.1 ⊆ R \ T) (fun A B hd => ⟨hd.1.1, hd.1.2.1⟩) ?_ (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩) ?_ ?_ ?_
    · intro A B hA hB
      exact ⟨fun hd => ⟨⟨hA, hB, hd.1.2.2⟩, rfl⟩,
        fun hd => ⟨⟨hA.trans Finset.sdiff_subset, hB.trans Finset.sdiff_subset, hd.1.2.2⟩, rfl⟩⟩
    · intro A B A' B' d d' e
      have e1 : (R \ T) \ (A'.1 ∪ B'.1) = (R \ T) \ (A.1 ∪ B.1) := e
      show R \ (A'.1 ∪ B'.1) = R \ (A.1 ∪ B.1)
      rw [union_eq_of_eve (deal_card d.1).2 (deal_card d'.1).2 e1]
    · rintro A ⟨hA, hA2⟩ B ⟨hB, hB2⟩ ⟨hd, hk⟩
      have hc := hcls A B hA2 hB2 hk
      rw [inf_eq_top_iff] at hc
      have a2 : k0 = A.2 := by
        refine op3 ⊤ _ _ (hk0.trans ?_)
        have hA3 := hA2
        rw [hc.1] at hA3
        exact hA3.symm
      exact ⟨⟨(A.1, ()), hA, Finset.subset_sdiff.2 ⟨hd.1, (hdis _).1 hc.1⟩, Prod.ext rfl a2⟩,
        ⟨(B.1, ()), hB, Finset.subset_sdiff.2 ⟨hd.2.1, (hdis _).1 hc.2⟩,
          Prod.ext rfl (a2.trans hk)⟩⟩
    · intro A hA B hB hd
      have c1 := (hdis A.1).2 (Finset.subset_sdiff.1 hd.1.1).2
      have c2 := (hdis B.1).2 (Finset.subset_sdiff.1 hd.1.2.1).2
      refine ⟨⟨hA, by show op (cls A.1) k0 = s; rw [c1]; exact hk0⟩, hB, fun j hj hjs => ?_⟩
      have : j = ⊤ := op1 j hj ⊤ (Finset.mem_insert_self _ _) k0 (hjs.trans hk0.symm)
      show j ⊓ cls B.1 = ⊤
      rw [this, c2, inf_top_eq]
  · -- the best card is named
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 htop
    have hbest : ∀ A B : Finset ℕ × K, (keyGame R a b K).deal A B → op (cls A.1) A.2 = s →
        (∀ j ∈ S, op j B.2 = s → j ⊓ cls B.1 = v) → (A.1 ∪ B.1).min = (z : WithTop ℕ) := by
      intro A B hd h1 h2
      have h3 : ((A.1 ∪ B.1) ∩ T).min = (z : WithTop ℕ) :=
        ((hinf _ _).symm.trans (hcls A B h1 h2 hd.2)).trans hz.symm
      obtain ⟨h4, h5⟩ := min_eq_iff.1 h3
      obtain ⟨h6, h7⟩ := Finset.mem_inter.1 h4
      refine min_eq_iff.2 ⟨h6, fun y hy => ?_⟩
      by_cases hyT : y ∈ T
      · exact h5 y (Finset.mem_inter.2 ⟨hy, hyT⟩)
      · exact (hlow z h7 y ((deal_card hd.1).2 hy) hyT).le
    refine .leaf ⟨?_, ?_, ?_⟩
    · rintro A ⟨hA, hA2⟩ B ⟨hB, hB2⟩ hd
      have key : ∀ A1 B1 : Finset ℕ × K, A1.1 ∈ X → B1.1 ∈ Y → (keyGame R a b K).deal A1 B1 →
          (keyGame R a b K).eve A1 B1 = (keyGame R a b K).eve A B →
          ∃ k, op (cls A1.1) k = s ∧ ∀ j ∈ S, op j k = s → j ⊓ cls B1.1 = v := by
        intro A1 B1 _ _ d1 e1
        have e2 : A1.1 ∪ B1.1 = A.1 ∪ B.1 :=
          union_eq_of_eve (deal_card hd.1).2 (deal_card d1.1).2 e1
        obtain ⟨k, hk⟩ := op2 (cls A1.1) s
        refine ⟨k, hk, fun j hj hjs => ?_⟩
        have : j = cls A1.1 := op1 j hj _ (hclsS _) k (hjs.trans hk.symm)
        rw [this, hinf, e2, ← hinf]
        exact hcls A B hA2 hB2 hd.2
      obtain ⟨⟨A1, a1, B1, b1, d1, e1, o1⟩, ⟨A2, a2, B2, b2, d2, e2, o2⟩⟩ := hsec A hA B hB hd
      obtain ⟨k, k1, k2⟩ := key A1 B1 a1 b1 d1 e1
      obtain ⟨k', k1', k2'⟩ := key A2 B2 a2 b2 d2 e2
      exact ⟨⟨(A1.1, k), ⟨a1, k1⟩, (B1.1, k), ⟨b1, k2⟩, ⟨d1.1, rfl⟩, e1, o1⟩,
        ⟨(A2.1, k'), ⟨a2, k1'⟩, (B2.1, k'), ⟨b2, k2'⟩, ⟨d2.1, rfl⟩, e2, o2⟩⟩
    · rintro A ⟨_, hA2⟩ B ⟨_, hB2⟩ B' ⟨_, hB2'⟩ d d'
      exact informedA_of_best d.1 d'.1 (hbest A B d hA2 hB2) (hbest A B' d' hA2 hB2')
    · rintro B ⟨_, hB2⟩ A ⟨_, hA2⟩ A' ⟨_, hA2'⟩ d d'
      exact informedB_of_best d.1 d'.1 (hbest A B d hA2 hB2) (hbest A' B d' hA2' hB2)

/-! ### The rules for states in which all rest hands are allowed -/

/-- The rule for the mask, with `c` lowest cards. -/
theorem sol_mask {a b ε κ c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c ≤ ε) (hκ : c + 1 ≤ κ)
    (h : Sol a b (ε - c) 1) : Sol a b ε κ := by
  intro R K _ hR hK
  obtain ⟨T, hT, hTc, hlow⟩ := exists_low R c (by omega)
  exact mask hlow (by omega) (X := Set.univ) (Y := Set.univ) (secure_full ha hb)
    (h (R \ T) Unit (by rw [Finset.card_sdiff_of_subset hT]; omega) Fintype.card_unit)

/-- The rule for the question with sets of `m + 1` cards. -/
theorem sol_ask {a b ε κ m : ℕ} (h1 : Sol a (b + 1) ε κ) (h2 : Sol a b (ε + 1) (κ * (m + 1)))
    (ha : ε + 2 ≤ a) (hb : 1 ≤ b) : Sol (a + m) (b + 1) (ε + 1) κ := by
  intro R K _ hR hK
  obtain ⟨L, hL, hLc, hlow⟩ := exists_low R (ε + 2) (by omega)
  have hfin : Finite {U // U ∈ (R \ L).powersetCard (m + 1)} :=
    (Finset.finite_toSet ((R \ L).powersetCard (m + 1))).to_subtype
  refine InF.aliceStep (fun U : {U // U ∈ (R \ L).powersetCard (m + 1)} =>
    {A : Finset ℕ × K | (A.1 ∩ U.1).card = m}) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · rintro ⟨U, hU⟩
    obtain ⟨hU1, hU2⟩ := Finset.mem_powersetCard.1 hU
    have hUR := hU1.trans Finset.sdiff_subset
    refine ask_core (Y := Set.univ) (ε := ε + 1) hUR hU2 hL
      (fun u hu l hl => hlow l hl u (hUR hu) (Finset.mem_sdiff.1 (hU1 hu)).2) (by omega)
      (by omega) (h1 (R \ U) K (by rw [Finset.card_sdiff_of_subset hUR]; omega) hK)
      (h2 (R \ U) (K × {u // u ∈ U}) (by rw [Finset.card_sdiff_of_subset hUR]; omega) ?_)
    rw [Fintype.card_prod, hK, Fintype.card_coe, hU2]
  · rintro ⟨A, k⟩ _ ⟨B, k'⟩ _ ⟨hd, _⟩
    have hAc : A.card = a + m := hd.2.2.2.1
    obtain ⟨V, hV, hVc⟩ := Finset.exists_subset_card_eq (s := A \ L) (n := m)
      (by have := Finset.le_card_sdiff L A; omega)
    obtain ⟨y, hy⟩ : ((R \ L) \ A).Nonempty := by
      rw [← Finset.card_pos]
      have h3 := Finset.le_card_sdiff A (R \ L)
      rw [Finset.card_sdiff_of_subset hL] at h3
      omega
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 hy
    have hyV : y ∉ V := fun h => hy2 (Finset.mem_sdiff.1 (hV h)).1
    refine ⟨⟨insert y V, Finset.mem_powersetCard.2 ⟨Finset.insert_subset hy1 fun x hx => ?_,
      by rw [Finset.card_insert_of_notMem hyV, hVc]⟩⟩, ?_⟩
    · have h3 := Finset.mem_sdiff.1 (hV hx)
      exact Finset.mem_sdiff.2 ⟨hd.1 h3.1, h3.2⟩
    · show (A ∩ insert y V).card = m
      rw [Finset.inter_insert_of_notMem hy2, Finset.inter_eq_right.2 fun x hx =>
        (Finset.mem_sdiff.1 (hV hx)).1, hVc]

/-- From states to types. -/
theorem solvable_of_state {a b e : ℕ}
    (h : InF (keyGame (Finset.range (a + b + e)) a b Unit) Set.univ Set.univ) :
    Solvable a b e := by
  refine h.pushTo Prod.fst Prod.fst (fun _ => True) (fun _ => True) (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun A B _ _ => ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩) (fun _ _ _ _ _ _ h => h)
    (fun A _ B _ _ => ⟨⟨(A, ()), trivial, trivial, rfl⟩, ⟨(B, ()), trivial, trivial, rfl⟩⟩)
    (fun A _ B _ hd => ⟨⟨hd.1.1, hd.1.2.2.2.1⟩, ⟨hd.1.2.1, hd.1.2.2.2.2⟩⟩)

theorem Sol.solvable {a b e : ℕ} (h : Sol a b e 1) : Solvable a b e :=
  solvable_of_state (h _ Unit (Finset.card_range _) Fintype.card_unit)

/-! ### One hand of at least `e + 2` cards -/

/-- The pair question followed by the mask of its answer. -/
theorem sol_pair {a b ε : ℕ} (ha : ε + 2 ≤ a) (hb : 1 ≤ b) (h1 : Sol a (b + 1) ε 1)
    (h2 : Sol a b ε 1) : Sol (a + 1) (b + 1) (ε + 1) 1 :=
  sol_ask (m := 1) h1 (sol_mask (c := 1) (by omega) hb (by omega) (by omega) h2) ha hb

theorem sol_free : ∀ ε a b : ℕ, ε + 2 ≤ a → ε + 1 ≤ b → Sol a b ε 1 := by
  intro ε
  induction ε with
  | zero => exact fun a b ha hb => sol_end (by omega) hb
  | succ ε ih =>
    intro a b ha hb
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact sol_pair (by omega) (by omega) (ih a (b + 1) (by omega) (by omega))
      (ih a b (by omega) (by omega))

/-- One hand of at least `e + 2` cards, the other of at least `e + 1` cards. -/
theorem solvable_free {a b e : ℕ} (ha : e + 2 ≤ a) (hb : e + 1 ≤ b) : Solvable a b e :=
  (sol_free e a b ha hb).solvable

/-! ### A short hand -/

theorem sol_triangle : ∀ ε a b : ℕ, 2 ≤ b → ε * (ε + 1) / 2 + 2 ≤ a → Sol a b ε 1 := by
  intro ε
  induction ε with
  | zero => exact fun a b hb ha => sol_end (by omega) (by omega)
  | succ ε ih =>
    intro a b hb ha
    have hT : (ε + 1) * (ε + 1 + 1) / 2 = ε * (ε + 1) / 2 + (ε + 1) := by
      rw [show (ε + 1) * (ε + 1 + 1) = ε * (ε + 1) + (ε + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ (by omega)]
    have hε : ε ≤ ε * (ε + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rcases Nat.eq_zero_or_pos ε with rfl | h
      · simp
      · exact Nat.mul_le_mul_left ε (by omega)
    rw [hT] at ha
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + (ε + 1) := ⟨a - (ε + 1), by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    refine sol_ask (ih a (b + 1) hb (by omega)) ?_ (by omega) (by omega)
    refine sol_mask (c := ε + 1) (by omega) (by omega) le_rfl (by omega) ?_
    rw [Nat.sub_self]
    exact sol_end (by omega) (by omega)

/-- Bob holds at least two cards and Alice at least `e (e + 1) / 2 + 2`. -/
theorem solvable_triangle {a b e : ℕ} (hb : 2 ≤ b) (ha : e * (e + 1) / 2 + 2 ≤ a) :
    Solvable a b e := (sol_triangle e a b hb ha).solvable

theorem sol_power {m t e : ℕ} (hm : 1 ≤ m) (ht : e + 1 ≤ (m + 1) ^ t) :
    ∀ s i j ε a b : ℕ, i + j = t → ε + j = s + 1 → ε ≤ e → j + 1 ≤ b → m * s + 2 ≤ a →
      Sol a b ε ((m + 1) ^ i) := by
  intro s
  induction s with
  | zero =>
    intro i j ε a b hij hs hε hb ha
    rcases Nat.eq_zero_or_pos ε with rfl | h
    · exact sol_end (by omega) (by omega)
    · obtain rfl : i = t := by omega
      refine sol_mask (c := ε) (by omega) (by omega) le_rfl (by omega) ?_
      rw [Nat.sub_self]
      exact sol_end (by omega) (by omega)
  | succ s ih =>
    intro i j ε a b hij hs hε hb ha
    rcases ε with _ | ε
    · exact sol_end (by omega) (by omega)
    rcases j with _ | j
    · obtain rfl : i = t := by omega
      refine sol_mask (c := ε + 1) (by omega) (by omega) le_rfl (by omega) ?_
      rw [Nat.sub_self]
      exact sol_end (by omega) (by omega)
    rw [Nat.mul_succ] at ha
    have h1 : s ≤ m * s := Nat.le_mul_of_pos_left s hm
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + m := ⟨a - m, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    refine sol_ask (ih i (j + 1) ε a (b + 1) hij (by omega) (by omega) hb (by omega)) ?_
      (by omega) (by omega)
    rw [← Nat.pow_succ]
    exact ih (i + 1) j (ε + 1) a b (by omega) (by omega) hε (by omega) (by omega)

/-- With `μ ^ t ≥ e + 1`: Bob holds at least `t + 1` cards and Alice at least
`(μ - 1) (e + t - 1) + 2`. -/
theorem solvable_power {a b e μ t : ℕ} (he : 1 ≤ e) (hμ : 2 ≤ μ) (ht : e + 1 ≤ μ ^ t)
    (hb : t + 1 ≤ b) (ha : (μ - 1) * (e + t - 1) + 2 ≤ a) : Solvable a b e := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
  rw [Nat.add_sub_cancel] at ha
  exact (sol_power (by omega) ht (e + t - 1) 0 t e a b (by omega) (by omega) le_rfl hb ha).solvable

/-- With `l = ⌈log₂ (e + 1)⌉`: hands of at least `e + l + 1` and `l + 1` cards. -/
theorem solvable_log {a b e : ℕ} (he : 1 ≤ e) (hb : Nat.clog 2 (e + 1) + 1 ≤ b)
    (ha : e + Nat.clog 2 (e + 1) + 1 ≤ a) : Solvable a b e :=
  solvable_power (μ := 2) he le_rfl (Nat.le_pow_clog (by omega) _) hb (by omega)

/-! ## Two hands of `e + 1` cards

In the state for the induction Bob's rest hand meets `insert d L`, where `L` is the set of the live
cards and `d` is one more card of the rest deck. -/

/-! ### The smallest state: five cards, two for each player -/

section Base

instance decidableDeal (D : Finset ℕ) (a b : ℕ) (A B : Finset ℕ) :
    Decidable ((cardGame D a b).deal A B) :=
  inferInstanceAs (Decidable (A ⊆ D ∧ B ⊆ D ∧ Disjoint A B ∧ A.card = a ∧ B.card = b))

/-- The game of the five cards `0, ..., 4`. -/
abbrev five : Game (Finset ℕ) (Finset ℕ) (Finset ℕ) := cardGame (Finset.range 5) 2 2

/-- `GoodLeaf` for finite sets of hands of the five cards, written out. -/
def LeafCheck (F H : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, ∀ B ∈ H, five.deal A B →
    (∃ A' ∈ F, ∃ B' ∈ H, five.deal A' B' ∧
      Finset.range 5 \ (A' ∪ B') = Finset.range 5 \ (A ∪ B) ∧
      ∃ z ∈ A', (A' ∪ B').min = (z : WithTop ℕ)) ∧
    (∃ A' ∈ F, ∃ B' ∈ H, five.deal A' B' ∧
      Finset.range 5 \ (A' ∪ B') = Finset.range 5 \ (A ∪ B) ∧
      ∃ z ∈ B', (A' ∪ B').min = (z : WithTop ℕ))) ∧
  (∀ A ∈ F, ∀ B ∈ H, ∀ B' ∈ H, five.deal A B → five.deal A B' →
    (A ∪ B).min = (A ∪ B').min ∧
      ((∃ z ∈ A, (A ∪ B).min = (z : WithTop ℕ)) ↔ ∃ z ∈ A, (A ∪ B').min = (z : WithTop ℕ)) ∧
      ((∃ z ∈ B, (A ∪ B).min = (z : WithTop ℕ)) ↔ ∃ z ∈ B', (A ∪ B').min = (z : WithTop ℕ))) ∧
  (∀ B ∈ H, ∀ A ∈ F, ∀ A' ∈ F, five.deal A B → five.deal A' B →
    (A ∪ B).min = (A' ∪ B).min ∧
      ((∃ z ∈ A, (A ∪ B).min = (z : WithTop ℕ)) ↔ ∃ z ∈ A', (A' ∪ B).min = (z : WithTop ℕ)) ∧
      ((∃ z ∈ B, (A ∪ B).min = (z : WithTop ℕ)) ↔ ∃ z ∈ B, (A' ∪ B).min = (z : WithTop ℕ)))

instance (F H : Finset (Finset ℕ)) : Decidable (LeafCheck F H) := by
  unfold LeafCheck
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_) <;> infer_instance

/-- The box of two finite sets of hands of the five cards is in the family. -/
def InFive (F H : Finset (Finset ℕ)) : Prop := InF five {A | A ∈ F} {B | B ∈ H}

theorem InFive.leaf {F H : Finset (Finset ℕ)} (h : LeafCheck F H) : InFive F H := InF.leaf h

theorem InFive.alice {F F1 F2 H : Finset (Finset ℕ)} (h1 : InFive F1 H) (h2 : InFive F2 H)
    (e : F = F1 ∪ F2) : InFive F H := by
  subst e
  refine InF.aliceStep (fun i : Bool => {A | A ∈ cond i F1 F2}) ?_ ?_ ?_
  · rintro (_ | _)
    · exact h2
    · exact h1
  · rintro (_ | _) A hA _ _ _
    · exact Finset.mem_union_right _ hA
    · exact Finset.mem_union_left _ hA
  · intro A hA _ _ _
    rcases Finset.mem_union.1 hA with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

theorem InFive.bob {F H H1 H2 : Finset (Finset ℕ)} (h1 : InFive F H1) (h2 : InFive F H2)
    (e : H = H1 ∪ H2) : InFive F H := by
  subst e
  refine InF.bobStep (fun i : Bool => {B | B ∈ cond i H1 H2}) ?_ ?_ ?_
  · rintro (_ | _)
    · exact h2
    · exact h1
  · rintro (_ | _) B hB _ _ _
    · exact Finset.mem_union_right _ hB
    · exact Finset.mem_union_left _ hB
  · intro _ _ B hB _
    rcases Finset.mem_union.1 hB with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

/-- All hands of two of the five cards. -/
def allFive : Finset (Finset ℕ) := (Finset.range 5).powersetCard 2

/-- The hands of two of the five cards that contain `0`, `1` or `2`. -/
def nearFive : Finset (Finset ℕ) := allFive.filter fun B => ∃ i ∈ Finset.range 3, i ∈ B

theorem five_first : InFive allFive {{0, 1}, {0, 4}, {1, 2}, {1, 3}, {2, 3}} := by
  refine .alice (F1 := {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {2, 3}})
    (F2 := {{0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}} ∪
      {{0, 2}, {0, 4}, {1, 2}, {1, 4}, {2, 3}, {3, 4}})
    (.leaf (by decide +kernel)) (.alice ?_ ?_ rfl) (by decide +kernel)
  · refine .bob (H1 := {{0, 1}, {1, 2}}) (H2 := {{0, 4}, {1, 3}, {2, 3}})
      (.leaf (by decide +kernel)) ?_ (by decide +kernel)
    exact .alice (F1 := {{0, 3}, {0, 4}, {1, 3}, {2, 3}}) (F2 := {{0, 3}, {1, 4}, {2, 4}})
      (.leaf (by decide +kernel)) (.leaf (by decide +kernel)) (by decide +kernel)
  · refine .bob (H1 := {{0, 1}, {1, 3}}) (H2 := {{0, 4}, {1, 2}, {2, 3}})
      (.leaf (by decide +kernel)) ?_ (by decide +kernel)
    exact .alice (F1 := {{0, 2}, {0, 4}, {1, 2}, {2, 3}}) (F2 := {{0, 2}, {1, 4}, {3, 4}})
      (.leaf (by decide +kernel)) (.leaf (by decide +kernel)) (by decide +kernel)

theorem five_second :
    InFive allFive {{0, 2}, {0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}} := by
  refine .alice (F1 := {{0, 1}, {0, 2}, {0, 4}, {1, 2}, {1, 3}, {2, 3}, {3, 4}})
    (F2 := {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 4}, {2, 4}, {3, 4}}) ?_ ?_ (by decide +kernel)
  · refine .bob (H1 := {{0, 2}, {0, 3}, {2, 3}})
      (H2 := {{0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}})
      (.leaf (by decide +kernel)) ?_ (by decide +kernel)
    refine .alice (F1 := {{0, 1}, {0, 2}, {1, 2}, {3, 4}}) (F2 := {{0, 4}, {1, 3}, {2, 3}, {3, 4}})
      (.leaf (by decide +kernel)) ?_ (by decide +kernel)
    exact .bob (H1 := {{0, 3}, {0, 4}, {1, 3}, {2, 3}}) (H2 := {{0, 3}, {1, 4}, {2, 4}})
      (.leaf (by decide +kernel)) (.leaf (by decide +kernel)) (by decide +kernel)
  · refine .bob (H1 := {{0, 2}, {0, 4}, {2, 4}})
      (H2 := {{0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}})
      (.leaf (by decide +kernel)) ?_ (by decide +kernel)
    refine .alice (F1 := {{0, 1}, {0, 2}, {1, 2}, {3, 4}}) (F2 := {{0, 3}, {1, 4}, {2, 4}, {3, 4}})
      (.leaf (by decide +kernel)) ?_ (by decide +kernel)
    exact .bob (H1 := {{0, 3}, {0, 4}, {1, 4}, {2, 4}}) (H2 := {{0, 4}, {1, 3}, {2, 3}})
      (.leaf (by decide +kernel)) (.leaf (by decide +kernel)) (by decide +kernel)

theorem five_near : InFive allFive nearFive :=
  .bob five_first five_second (by decide +kernel)

/-- The state with five cards, for any names of the cards. -/
theorem near_base {R L : Finset ℕ} {d : ℕ} (hR : R.card = 5) (hL : L ⊆ R) (hLc : L.card = 2)
    (hlow : ∀ l ∈ L, ∀ r ∈ R, r ∉ L → l < r) (hd : d ∈ R) (hdL : d ∉ L) :
    InF (keyGame R 2 2 Unit) Set.univ {B | ∃ x ∈ insert d L, x ∈ B.1} := by
  obtain ⟨z0, z1, h01, rfl⟩ : ∃ z0 z1, z0 < z1 ∧ L = {z0, z1} := by
    obtain ⟨x, y, hxy, h⟩ := Finset.card_eq_two.1 hLc
    rcases lt_or_gt_of_ne hxy with h1 | h1
    · exact ⟨x, y, h1, h⟩
    · exact ⟨y, x, h1, by rw [h, Finset.pair_comm]⟩
  have hN : insert d ({z0, z1} : Finset ℕ) ⊆ R := Finset.insert_subset hd hL
  obtain ⟨p, q, _, hpq⟩ := Finset.card_eq_two.1
    (show (R \ insert d ({z0, z1} : Finset ℕ)).card = 2 by
      rw [Finset.card_sdiff_of_subset hN, Finset.card_insert_of_notMem hdL, hLc, hR])
  let σ : ℕ → ℕ := fun i =>
    if i = 0 then z0 else if i = 1 then z1 else if i = 2 then d else if i = 3 then p else q
  have s0 : σ 0 = z0 := rfl
  have s1 : σ 1 = z1 := rfl
  have s2 : σ 2 = d := rfl
  have himg : (Finset.range 5).image σ = R := by
    have h1 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
    have h2 : R = insert d {z0, z1} ∪ {p, q} := by
      rw [← hpq, Finset.union_sdiff_of_subset hN]
    rw [h1, h2]
    simp only [Finset.image_insert, Finset.image_singleton]
    show ({z0, z1, d, p, q} : Finset ℕ) = _
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  have hinj : Set.InjOn σ (Finset.range 5 : Finset ℕ) :=
    Finset.card_image_iff.1 (by rw [himg, hR, Finset.card_range])
  have inj : ∀ i ∈ Finset.range 5, ∀ j ∈ Finset.range 5, σ i = σ j → i = j :=
    fun i hi j hj h => hinj (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) h
  have m0 : 0 ∈ Finset.range 5 := by decide
  have m1 : 1 ∈ Finset.range 5 := by decide
  have m2 : 2 ∈ Finset.range 5 := by decide
  have hσR : ∀ i ∈ Finset.range 5, σ i ∈ R := fun i hi => by
    rw [← himg]; exact Finset.mem_image_of_mem σ hi
  have hhigh : ∀ i ∈ Finset.range 5, 2 ≤ i → σ i ∉ ({z0, z1} : Finset ℕ) := by
    intro i hi h2 h
    rcases Finset.mem_insert.1 h with h | h
    · have := inj i hi 0 m0 (h.trans s0.symm); omega
    · have := inj i hi 1 m1 ((Finset.mem_singleton.1 h).trans s1.symm); omega
  -- the order of the live cards is kept
  have ord : ∀ i j, i ≤ 1 → j ∈ Finset.range 5 → i ≤ j → σ i ≤ σ j := by
    intro i j hi hj hij
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · rcases Nat.eq_or_lt_of_le hij with rfl | h3
      · exact le_rfl
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
        rw [s0, s1]; exact h01.le
    · have h3 : σ i ∈ ({z0, z1} : Finset ℕ) := by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · rw [s0]; exact Finset.mem_insert_self _ _
        · obtain rfl : i = 1 := by omega
          rw [s1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (hlow _ h3 _ (hσR j hj) (hhigh j hj h2)).le
  have best : ∀ A B, five.deal A B → ∃ i : ℕ, (A ∪ B).min = (i : WithTop ℕ) ∧
      (A.image σ ∪ B.image σ).min = (σ i : WithTop ℕ) := by
    intro A B h
    obtain ⟨l, hl, hl'⟩ := exists_live (L := {0, 1}) h (by decide) (by decide)
    obtain ⟨i, hi⟩ := Finset.min_of_mem hl'
    obtain ⟨h1, h2⟩ := min_eq_iff.1 hi
    have hl1 : l ≤ 1 := by
      rcases Finset.mem_insert.1 hl with rfl | h
      · omega
      · rw [Finset.mem_singleton.1 h]
    refine ⟨i, hi, ?_⟩
    rw [← Finset.image_union]
    refine min_eq_iff.2 ⟨Finset.mem_image_of_mem σ h1, fun y hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    exact ord i j ((h2 l hl').trans hl1) ((deal_card h).2 hj) (h2 j hj)
  have mem : ∀ A ⊆ Finset.range 5, ∀ i ∈ Finset.range 5, (σ i ∈ A.image σ ↔ i ∈ A) := by
    intro A hA i hi
    constructor
    · intro h
      obtain ⟨j, hj, h⟩ := Finset.mem_image.1 h
      rwa [← inj j (hA hj) i hi h]
    · exact Finset.mem_image_of_mem σ
  have crd : ∀ A ⊆ Finset.range 5, (A.image σ).card = A.card := fun A hA =>
    Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 hA))
  have lift : ∀ A ⊆ R, A.card = 2 → ∃ A0 ∈ allFive, A0 ⊆ Finset.range 5 ∧ A0.image σ = A := by
    intro A hA hAc
    rw [← himg] at hA
    obtain ⟨A0, h1, h2⟩ := Finset.subset_image_iff.1 hA
    exact ⟨A0, Finset.mem_powersetCard.2 ⟨h1, by rw [← crd A0 h1, h2, hAc]⟩, h1, h2⟩
  refine InF.pushTo five_near (fun A => (A.image σ, ())) (fun B => (B.image σ, ()))
    (fun A => A ⊆ Finset.range 5) (fun B => B ⊆ Finset.range 5) (fun A B h => ⟨h.1, h.2.1⟩)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro A B hA hB
    constructor
    · rintro ⟨⟨_, _, h3, h4, h5⟩, _⟩
      exact ⟨hA, hB, Finset.disjoint_left.2 fun x hx hx' => Finset.disjoint_left.1 h3
        (Finset.mem_image_of_mem σ hx) (Finset.mem_image_of_mem σ hx'),
        (crd A hA).symm.trans h4, (crd B hB).symm.trans h5⟩
    · rintro ⟨_, _, h3, h4, h5⟩
      refine ⟨⟨?_, ?_, Finset.disjoint_left.2 fun y hy hy' => ?_, (crd A hA).trans h4,
        (crd B hB).trans h5⟩, rfl⟩
      · rw [← himg]; exact Finset.image_subset_image hA
      · rw [← himg]; exact Finset.image_subset_image hB
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.disjoint_left.1 h3 hx ((mem B hB x (hA hx)).1 hy')
  · intro A B A' B' d1 d2 e
    obtain ⟨i, h1, h2⟩ := best A B d1
    obtain ⟨j, h3, h4⟩ := best A' B' d2
    have e' : (A ∪ B).min = (A' ∪ B').min := e
    rw [h1, h3] at e'
    have e2 : i = j := WithTop.coe_inj.1 e'
    exact h2.trans (by rw [e2]; exact h4.symm)
  · intro A B d1
    obtain ⟨i, h1, h2⟩ := best A B d1
    have hi := (deal_card d1).2 (Finset.mem_of_min h1)
    exact ⟨(owner_iff h2).trans ((mem A d1.1 i hi).trans (owner_iff h1).symm),
      (owner_iff h2).trans ((mem B d1.2.1 i hi).trans (owner_iff h1).symm)⟩
  · intro A B A' B' d1 d2 e
    have e' := union_eq_of_eve (deal_card d1).2 (deal_card d2).2 e
    show R \ (A'.image σ ∪ B'.image σ) = R \ (A.image σ ∪ B.image σ)
    rw [← Finset.image_union, ← Finset.image_union, e']
  · rintro ⟨A, _⟩ _ ⟨B, _⟩ ⟨x, hx, hxB⟩ ⟨hd', _⟩
    obtain ⟨A0, a1, a2, a3⟩ := lift A hd'.1 hd'.2.2.2.1
    obtain ⟨B0, b1, b2, b3⟩ := lift B hd'.2.1 hd'.2.2.2.2
    have hxB : x ∈ B0.image σ := by rw [b3]; exact hxB
    refine ⟨⟨A0, a1, a2, Prod.ext a3 rfl⟩, ⟨B0, Finset.mem_filter.2 ⟨b1, ?_⟩, b2,
      Prod.ext b3 rfl⟩⟩
    have : ∃ i ∈ Finset.range 3, σ i = x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨2, by decide, s2⟩
      · exact ⟨0, by decide, s0⟩
      · exact ⟨1, by decide, s1⟩
    obtain ⟨i, hi, rfl⟩ := this
    have hi5 : i ∈ Finset.range 5 := Finset.range_subset_range.2 (by omega) hi
    exact ⟨i, hi, (mem B0 b2 i hi5).1 hxB⟩
  · intro A _ B hB d1
    refine ⟨trivial, ?_⟩
    have hB' : B ∈ allFive.filter fun B => ∃ i ∈ Finset.range 3, i ∈ B := hB
    obtain ⟨i, hi, hiB⟩ := (Finset.mem_filter.1 hB').2
    refine ⟨σ i, ?_, Finset.mem_image_of_mem σ hiB⟩
    have hi3 := Finset.mem_range.1 hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [s0]; simp
    · rw [s1]; simp
    · rw [s2]; simp

end Base

/-! ### The induction -/

/-- Alice says that her hand is contained in `N = insert d L`. If this leaves only one card of `N`
for Bob, the play is at its end. -/
theorem near_leaf {R N : Finset ℕ} {a b z0 d : ℕ} (hNR : N ⊆ R) (hNc : N.card ≤ a + 1)
    (hz0 : z0 ∈ N) (hz : ∀ r ∈ R, z0 ≤ r) (hd : d ∈ N) (hdz : d ≠ z0) :
    GoodLeaf (keyGame R a b Unit) {A | A.1 ⊆ N} {B | ∃ x ∈ N, x ∈ B.1} := by
  have fact : ∀ A B, (cardGame R a b).deal A B → A ⊆ N → (∃ x ∈ N, x ∈ B) →
      ∃ p ∈ N, A = N.erase p ∧ p ∈ B := by
    rintro A B h hA ⟨p, hp, hpB⟩
    refine ⟨p, hp, ?_, hpB⟩
    refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2 ⟨?_, hA hx⟩) ?_
    · rintro rfl
      exact Finset.disjoint_left.1 h.2.2.1 hx hpB
    · rw [Finset.card_erase_of_mem hp, h.2.2.2.1]; omega
  have hbest : ∀ A B, (cardGame R a b).deal A B → A ⊆ N → (∃ x ∈ N, x ∈ B) →
      (A ∪ B).min = (z0 : WithTop ℕ) := by
    intro A B h hA hB
    obtain ⟨p, _, e, hpB⟩ := fact A B h hA hB
    refine min_eq_iff.2 ⟨?_, fun y hy => hz y ((deal_card h).2 hy)⟩
    by_cases h0 : z0 = p
    · rw [h0]; exact Finset.mem_union_right _ hpB
    · rw [e]; exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h0, hz0⟩)
  -- Bob may have any card of `N`
  have sw : ∀ A B, (cardGame R a b).deal A B → A ⊆ N → (∃ x ∈ N, x ∈ B) → ∀ q ∈ N,
      (cardGame R a b).deal (N.erase q) (insert q (B \ N)) ∧
        N.erase q ∪ insert q (B \ N) = A ∪ B := by
    intro A B h hA hB q hq
    obtain ⟨p, hp, rfl, hpB⟩ := fact A B h hA hB
    have hBN : B \ N = B.erase p := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun e => h2 (e ▸ hp), h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun h3 => Finset.disjoint_left.1 h.2.2.1 (Finset.mem_erase.2 ⟨h1, h3⟩) h2⟩
    have hU : N.erase q ∪ insert q (B \ N) = N.erase p ∪ B := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff]
      by_cases h1 : x = q
      · subst h1
        by_cases h2 : x = p
        · subst h2; simp [hpB]
        · simp [h2, hq]
      · by_cases h2 : x = p
        · subst h2; simp [h1, hp, hpB]
        · simp only [ne_eq, h1, h2, not_false_eq_true, true_and, false_or]
          tauto
    refine ⟨⟨(Finset.erase_subset _ _).trans hNR, ?_, ?_, ?_, ?_⟩, hU⟩
    · exact (Finset.subset_union_right.trans hU.subset).trans (deal_card h).2
    · refine Finset.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
      rcases Finset.mem_insert.1 hx' with h3 | h3
      · exact h1 h3
      · exact (Finset.mem_sdiff.1 h3).2 h2
    · rw [Finset.card_erase_of_mem hq, ← Finset.card_erase_of_mem hp]; exact h.2.2.2.1
    · rw [Finset.card_insert_of_notMem fun h1 => (Finset.mem_sdiff.1 h1).2 hq, hBN,
        Finset.card_erase_add_one hpB]
      exact h.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, _⟩ hA ⟨B, _⟩ hB ⟨h, _⟩
    have hm := hbest A B h hA hB
    obtain ⟨d1, u1⟩ := sw A B h hA hB d hd
    obtain ⟨d2, u2⟩ := sw A B h hA hB z0 hz0
    refine ⟨⟨(N.erase d, ()), Finset.erase_subset _ _, (insert d (B \ N), ()),
        ⟨d, hd, Finset.mem_insert_self _ _⟩, ⟨d1, rfl⟩, ?_, ?_⟩,
      ⟨(N.erase z0, ()), Finset.erase_subset _ _, (insert z0 (B \ N), ()),
        ⟨z0, hz0, Finset.mem_insert_self _ _⟩, ⟨d2, rfl⟩, ?_, ?_⟩⟩
    · show R \ (N.erase d ∪ insert d (B \ N)) = R \ (A ∪ B)
      rw [u1]
    · refine ⟨z0, Finset.mem_erase.2 ⟨Ne.symm hdz, hz0⟩, ?_⟩
      show (N.erase d ∪ insert d (B \ N)).min = _
      rw [u1]; exact hm
    · show R \ (N.erase z0 ∪ insert z0 (B \ N)) = R \ (A ∪ B)
      rw [u2]
    · refine ⟨z0, Finset.mem_insert_self _ _, ?_⟩
      show (N.erase z0 ∪ insert z0 (B \ N)).min = _
      rw [u2]; exact hm
  · intro A hA B hB B' hB' d1 d2
    exact informedA_of_best d1.1 d2.1 (hbest _ _ d1.1 hA hB) (hbest _ _ d2.1 hA hB')
  · intro B hB A hA A' hA' d1 d2
    exact informedB_of_best d1.1 d2.1 (hbest _ _ d1.1 hA hB) (hbest _ _ d2.1 hA' hB)

/-- Alice holds any `a ≥ ε + 1` cards of the rest deck, Bob's rest hand meets `insert d L`, where
`L` is the set of the `ε + 1` live cards, and Bob holds at least `ε + 2` cards or both hold
`ε + 1` cards. -/
theorem near_solvable : ∀ (ε a b : ℕ) (R L : Finset ℕ) (d : ℕ), R.card = a + b + ε → L ⊆ R →
    L.card = ε + 1 → (∀ l ∈ L, ∀ r ∈ R, r ∉ L → l < r) → d ∈ R → d ∉ L → ε + 1 ≤ a →
    (ε + 2 ≤ b ∨ (a = ε + 1 ∧ b = ε + 1)) →
    InF (keyGame R a b Unit) Set.univ {B | ∃ x ∈ insert d L, x ∈ B.1} := by
  intro ε
  induction ε with
  | zero =>
    intro a b R L d hR hL hLc hlow hd hdL ha hb
    exact .leaf (leaf_end (Y := {B | ∃ x ∈ insert d L, x ∈ B}) (by omega) (by omega)
      (secure_near (by omega) (by omega) hL hlow hd hdL (by omega)))
  | succ ε ih =>
    intro a b R L d hR hL hLc hlow hd hdL ha hb
    by_cases hbase : ε = 0 ∧ a = 2 ∧ b = 2
    · obtain ⟨rfl, rfl, rfl⟩ := hbase
      exact near_base (by omega) hL hLc hlow hd hdL
    have hb3 : 3 ≤ b := by omega
    have hNR : insert d L ⊆ R := Finset.insert_subset hd hL
    have hNc : (insert d L).card = ε + 3 := by rw [Finset.card_insert_of_notMem hdL, hLc]
    have hLne : L.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨z0, hz0, hz0'⟩ : ∃ z0 ∈ L, ∀ r ∈ R, z0 ≤ r := by
      refine ⟨L.min' hLne, L.min'_mem hLne, fun r hr => ?_⟩
      by_cases h : r ∈ L
      · exact L.min'_le r h
      · exact (hlow _ (L.min'_mem hLne) r hr h).le
    refine InF.aliceStep (fun i : Option {U // U ∈ (R \ insert d L).powersetCard 2} =>
      i.elim {A : Finset ℕ × Unit | A.1 ⊆ insert d L}
        fun U => {A : Finset ℕ × Unit | (A.1 ∩ U.1).card = 1}) ?_
      (fun _ _ _ _ _ _ => trivial) ?_
    swap
    · -- every hand has an announcement
      rintro ⟨A, k⟩ _ ⟨B, k'⟩ _ ⟨h, _⟩
      by_cases hA : A ⊆ insert d L
      · exact ⟨none, hA⟩
      obtain ⟨x, hx, hxN⟩ := Finset.not_subset.1 hA
      obtain ⟨y, hy⟩ : ((R \ insert d L) \ A).Nonempty := by
        rw [← Finset.card_pos]
        have h1 := Finset.le_card_sdiff A (R \ insert d L)
        rw [Finset.card_sdiff_of_subset hNR, hNc, show A.card = a from h.2.2.2.1] at h1
        omega
      obtain ⟨hy1, hyA⟩ := Finset.mem_sdiff.1 hy
      have hxy : x ≠ y := fun e => hyA (e ▸ hx)
      refine ⟨some ⟨{x, y}, Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hxy⟩⟩, ?_⟩
      · exact Finset.insert_subset (Finset.mem_sdiff.2 ⟨h.1 hx, hxN⟩)
          (Finset.singleton_subset_iff.2 hy1)
      · show (A ∩ {x, y}).card = 1
        rw [Finset.inter_insert_of_mem hx, Finset.inter_singleton_of_notMem hyA]
        rfl
    rintro (_ | ⟨U, hU⟩)
    · -- Alice's hand is contained in `insert d L`
      by_cases ha2 : a = ε + 2
      · exact .leaf (near_leaf hNR (by omega) (Finset.mem_insert_of_mem hz0) hz0'
          (Finset.mem_insert_self d L) fun e => hdL (e ▸ hz0))
      · refine .leaf (goodLeaf_of_noDeal ?_)
        rintro ⟨A, _⟩ hA ⟨B, _⟩ ⟨x, hx, hxB⟩ ⟨h, _⟩
        have h1 : A ⊆ (insert d L).erase x := fun y hy => Finset.mem_erase.2
          ⟨fun e => Finset.disjoint_left.1 h.2.2.1 hy (e ▸ hxB), hA hy⟩
        have h2 := Finset.card_le_card h1
        rw [Finset.card_erase_of_mem hx, hNc, show A.card = a from h.2.2.2.1] at h2
        omega
    · -- the question
      obtain ⟨hU1, hU2⟩ := Finset.mem_powersetCard.1 hU
      have hUR := hU1.trans Finset.sdiff_subset
      have hUN : ∀ u ∈ U, u ∉ insert d L := fun u hu => (Finset.mem_sdiff.1 (hU1 hu)).2
      have hUL : ∀ u ∈ U, u ∉ L := fun u hu h => hUN u hu (Finset.mem_insert_of_mem h)
      have hRUc : (R \ U).card = a + b + ε - 1 := by
        rw [Finset.card_sdiff_of_subset hUR]; omega
      have hNRU : ∀ x ∈ insert d L, x ∈ R \ U := fun x hx =>
        Finset.mem_sdiff.2 ⟨hNR hx, fun h => hUN x h hx⟩
      have hLRU : L ⊆ R \ U := fun x hx => hNRU x (Finset.mem_insert_of_mem hx)
      have hdRU : d ∈ R \ U := hNRU d (Finset.mem_insert_self d L)
      have hlowU : ∀ l ∈ L, ∀ r ∈ R \ U, r ∉ L → l < r := fun l hl r hr hrL =>
        hlow l hl r (Finset.mem_sdiff.1 hr).1 hrL
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      refine ask_core (Y := {B | ∃ x ∈ insert d L, x ∈ B}) (ε := ε + 1) hUR hU2 hL
        (fun u hu l hl => hlow l hl u (hUR hu) (hUL u hu)) (by omega) (by omega) ?_ ?_
      · -- Bob holds neither card; the highest live card `x0` is not live any more
        have hx0 := L.max'_mem hLne
        have hL'c : (L.erase (L.max' hLne)).card = ε + 1 := by
          rw [Finset.card_erase_of_mem hx0, hLc]; rfl
        have hlow' : ∀ l ∈ L.erase (L.max' hLne), ∀ r ∈ R \ U, r ∉ L.erase (L.max' hLne) →
            l < r := by
          intro l hl r hr hrL
          obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hl
          by_cases h3 : r = L.max' hLne
          · rw [h3]; exact lt_of_le_of_ne (L.le_max' l h2) h1
          · exact hlowU l h2 r hr fun h4 => hrL (Finset.mem_erase.2 ⟨h3, h4⟩)
        refine InF.bobStep (fun i : Bool =>
          {B : Finset ℕ × Unit | ∃ x ∈ insert (cond i d (L.max' hLne)) (L.erase (L.max' hLne)),
            x ∈ B.1}) ?_ ?_ ?_
        · rintro (_ | _)
          · exact ih a (b + 1) (R \ U) _ _ (by omega) ((Finset.erase_subset _ _).trans hLRU) hL'c
              hlow' (hLRU hx0) (Finset.notMem_erase _ _) (by omega) (by omega)
          · exact ih a (b + 1) (R \ U) _ _ (by omega) ((Finset.erase_subset _ _).trans hLRU) hL'c
              hlow' hdRU (fun h => hdL (Finset.mem_of_mem_erase h)) (by omega) (by omega)
        · rintro (_ | _) B ⟨x, hx, hxB⟩ _ _ _
          · refine ⟨x, ?_, hxB⟩
            rcases Finset.mem_insert.1 hx with h | h
            · rw [h]; exact Finset.mem_insert_of_mem hx0
            · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h)
          · refine ⟨x, ?_, hxB⟩
            rcases Finset.mem_insert.1 hx with h | h
            · rw [h]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h)
        · rintro _ _ B ⟨x, hx, hxB⟩ _
          rcases Finset.mem_insert.1 hx with h | h
          · exact ⟨true, x, by rw [h]; exact Finset.mem_insert_self _ _, hxB⟩
          · by_cases h3 : x = L.max' hLne
            · exact ⟨false, x, by rw [h3]; exact Finset.mem_insert_self _ _, hxB⟩
            · exact ⟨true, x, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h3, h⟩), hxB⟩
      · -- Bob holds one of the two cards; the mask with the lowest card `z0`
        have hsec : Secure (keyGame (R \ U) a b (Unit × {u // u ∈ U})) Set.univ
            {B | ∃ x ∈ insert d L, x ∈ B.1} :=
          secure_near (by omega) (by omega) hLRU hlowU hdRU hdL (by omega)
        have hz0U : ({z0} : Finset ℕ) ⊆ R \ U := Finset.singleton_subset_iff.2 (hLRU hz0)
        have hrec : InF (keyGame ((R \ U) \ {z0}) a b Unit) Set.univ
            {B | ∃ x ∈ insert d L, x ∈ B.1} := by
          have hnot : ∀ x, x ∈ insert d L → x ≠ z0 → x ∈ insert d (L.erase z0) := by
            intro x hx h
            rcases Finset.mem_insert.1 hx with h1 | h1
            · rw [h1]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, h1⟩)
          refine (ih a b ((R \ U) \ {z0}) (L.erase z0) d ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
            (by omega)).congr fun A B h => ⟨?_, ?_⟩
          · rw [Finset.card_sdiff_of_subset hz0U, Finset.card_singleton]; omega
          · intro x hx
            obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
            exact Finset.mem_sdiff.2 ⟨hLRU h2, fun h => h1 (Finset.mem_singleton.1 h)⟩
          · rw [Finset.card_erase_of_mem hz0, hLc]; rfl
          · intro l hl r hr hrL
            obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hr
            exact hlowU l (Finset.mem_of_mem_erase hl) r h1 fun h3 => hrL
              (Finset.mem_erase.2 ⟨fun e => h2 (Finset.mem_singleton.2 e), h3⟩)
          · exact Finset.mem_sdiff.2 ⟨hdRU, fun h => hdL (Finset.mem_singleton.1 h ▸ hz0)⟩
          · exact fun h => hdL (Finset.mem_of_mem_erase h)
          · rintro ⟨h1, x, hx, hxB⟩
            refine ⟨h1, x, ?_, hxB⟩
            rcases Finset.mem_insert.1 hx with h | h
            · rw [h]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h)
          · rintro ⟨h1, x, hx, hxB⟩
            exact ⟨h1, x, hnot x hx fun e => (Finset.mem_sdiff.1 (h.1.2.1 hxB)).2
              (Finset.mem_singleton.2 e), hxB⟩
        refine (mask (T := {z0}) (X := Set.univ) (Y := {B | ∃ x ∈ insert d L, x ∈ B})
          ?_ ?_ hsec hrec).congr fun A B _ => ⟨?_, ?_⟩
        · intro t ht r hr hrt
          rw [Finset.mem_singleton.1 ht]
          exact lt_of_le_of_ne (hz0' r (Finset.mem_sdiff.1 hr).1)
            fun e => hrt (Finset.mem_singleton.2 e.symm)
        · rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_coe, hU2, Finset.card_singleton]
        · rintro ⟨h1, x, hx, hxB⟩
          exact ⟨h1, x, hx, Finset.mem_union_left _ hxB⟩
        · rintro ⟨h1, x, hx, hxB⟩
          refine ⟨h1, x, hx, (Finset.mem_union.1 hxB).resolve_right fun h => ?_⟩
          rw [Finset.mem_singleton.1 h] at hx
          exact hUN _ B.2.2.2 hx

/-! ### Two large hands -/

/-- Bob holds at least `e + 2` cards or both hold `e + 1` cards: Bob first names a card `d` such
that his hand contains `d` or a live card. -/
theorem solvable_near {a b e : ℕ} (ha : e + 1 ≤ a) (hb : e + 2 ≤ b ∨ (a = e + 1 ∧ b = e + 1)) :
    Solvable a b e := by
  refine solvable_of_state ?_
  obtain ⟨L, hL, hLc, hlow⟩ := exists_low (Finset.range (a + b + e)) (e + 1)
    (by rw [Finset.card_range]; omega)
  have hsplit := Finset.card_sdiff_of_subset hL
  rw [Finset.card_range, hLc] at hsplit
  refine InF.bobStep (fun d : {d // d ∈ Finset.range (a + b + e) \ L} =>
    {B : Finset ℕ × Unit | ∃ x ∈ insert d.1 L, x ∈ B.1}) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · rintro ⟨d, hd⟩
    obtain ⟨hd1, hd2⟩ := Finset.mem_sdiff.1 hd
    exact near_solvable e a b _ L d (Finset.card_range _) hL hLc hlow hd1 hd2 ha hb
  · rintro ⟨A, _⟩ _ ⟨B, _⟩ _ ⟨h, _⟩
    obtain ⟨d0, hd0⟩ : (Finset.range (a + b + e) \ L).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨x, hx⟩ : B.Nonempty := by
      have h1 : B.card = b := h.2.2.2.2
      rw [← Finset.card_pos]; omega
    by_cases hxL : x ∈ L
    · exact ⟨⟨d0, hd0⟩, x, Finset.mem_insert_of_mem hxL, hx⟩
    · exact ⟨⟨x, Finset.mem_sdiff.2 ⟨h.2.1 hx, hxL⟩⟩, x, Finset.mem_insert_self _ _, hx⟩

/-- If Alice and Bob hold at least `e + 1` cards each, the type is solvable. -/
theorem solvable_of_large_hands {a b e : ℕ} (ha : e + 1 ≤ a) (hb : e + 1 ≤ b) :
    Solvable a b e := by
  by_cases h : e + 2 ≤ a
  · exact solvable_free h hb
  · exact solvable_near ha (by omega)

theorem solvable_two_two_one : Solvable 2 2 1 := solvable_of_large_hands le_rfl le_rfl

theorem solvable_three_two_one : Solvable 3 2 1 := solvable_of_large_hands (by omega) le_rfl

theorem solvable_four_three_two : Solvable 4 3 2 := solvable_of_large_hands (by omega) le_rfl

/-- If Eve holds one card, the solvable types are those with at least two cards for each player,
for both kinds of stops. -/
theorem solvable_one_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Solvable a b 1 ↔ 2 ≤ a ∧ 2 ≤ b) ∧ (SilentSolvable a b 1 ↔ 2 ≤ a ∧ 2 ≤ b) := by
  have h1 : SilentSolvable a b 1 → 2 ≤ a ∧ 2 ≤ b := by
    intro h
    constructor
    · by_contra h2
      obtain rfl : a = 1 := by omega
      exact (one_card_unsolvable (n := b) le_rfl).2.1 h
    · by_contra h2
      obtain rfl : b = 1 := by omega
      exact (one_card_unsolvable (n := a) le_rfl).1 h
  have h2 : 2 ≤ a ∧ 2 ≤ b → Solvable a b 1 := fun h => solvable_of_large_hands h.1 h.2
  exact ⟨⟨fun h => h1 h.silent, h2⟩, ⟨h1, fun h => (h2 h).silent⟩⟩

/-- For given `b, e ≥ 1` some hand size of Alice makes the type solvable if and only if Bob holds
at least two cards. -/
theorem exists_solvable_iff {b e : ℕ} (hb : 1 ≤ b) (he : 1 ≤ e) :
    ((∃ a, 1 ≤ a ∧ Solvable a b e) ↔ 2 ≤ b) ∧ ((∃ a, 1 ≤ a ∧ SilentSolvable a b e) ↔ 2 ≤ b) := by
  have h1 : (∃ a, 1 ≤ a ∧ SilentSolvable a b e) → 2 ≤ b := by
    rintro ⟨a, _, h⟩
    by_contra h2
    obtain rfl : b = 1 := by omega
    exact (one_card_unsolvable (n := a) he).1 h
  have h2 : 2 ≤ b → ∃ a, 1 ≤ a ∧ Solvable a b e := fun h =>
    ⟨e * (e + 1) / 2 + 2, by omega, solvable_triangle h le_rfl⟩
  refine ⟨⟨fun ⟨a, ha, h⟩ => h1 ⟨a, ha, h.silent⟩, h2⟩, ⟨h1, fun h => ?_⟩⟩
  obtain ⟨a, ha, h3⟩ := h2 h
  exact ⟨a, ha, h3.silent⟩

/-! ## Theorem C (ii) from two computations

The paper proves that the types `(2, 2, 2)` and `(3, 2, 2)` are not solvable by exact computations
(Proposition 6.3). These two results are not proved here. They are the named hypotheses `h222` and
`h322` of the theorems below, which carry out the rest of the proof of Theorem C (ii): the step from
`e` to `e - 1`, applied `e - 2` times, and the exchange of Alice and Bob. -/

/-- The exchange of Alice and Bob, for public stops. -/
theorem solvable_comm {a b e : ℕ} : Solvable a b e ↔ Solvable b a e :=
  ⟨Solvable.swap, Solvable.swap⟩

/-- The exchange of Alice and Bob, for silent stops. -/
theorem silentSolvable_comm {a b e : ℕ} : SilentSolvable a b e ↔ SilentSolvable b a e :=
  ⟨SilentSolvable.swap, SilentSolvable.swap⟩

/-- The step from `e + 1` to `e`, applied several times, for public stops. -/
theorem solvable_of_le {a b e e' : ℕ} (he : e ≤ e') (h : Solvable a b e') : Solvable a b e := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  clear he
  induction d with
  | zero => exact h
  | succ d ih =>
    have h' : Solvable a b (e + d + 1) := h
    exact ih (solvable_pred h')

/-- The step from `e + 1` to `e`, applied several times, for silent stops. -/
theorem silentSolvable_of_le {a b e e' : ℕ} (he : e ≤ e') (h : SilentSolvable a b e') :
    SilentSolvable a b e := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  clear he
  induction d with
  | zero => exact h
  | succ d ih =>
    have h' : SilentSolvable a b (e + d + 1) := h
    exact ih (silentSolvable_pred h')

/-- If the box of all hands of `(a, b, e₀)` is not in the family for silent stops, then for every
`e ≥ e₀` the type `(a, b, e)` is not solvable, neither with public nor with silent stops. -/
theorem unsolvable_of_le {a b e₀ e : ℕ} (h0 : ¬ SilentSolvable a b e₀) (he : e₀ ≤ e) :
    ¬ SilentSolvable a b e ∧ ¬ Solvable a b e :=
  ⟨fun h => h0 (silentSolvable_of_le he h), fun h => h0 (silentSolvable_of_le he h.silent)⟩

/-- Theorem C (ii) for `(2, 2, e)`, from the computation for `(2, 2, 2)`, the hypothesis `h222`. -/
theorem unsolvable_two_two (h222 : ¬ SilentSolvable 2 2 2) {e : ℕ} (he : 2 ≤ e) :
    ¬ SilentSolvable 2 2 e ∧ ¬ Solvable 2 2 e :=
  unsolvable_of_le h222 he

/-- Theorem C (ii) for `(3, 2, e)` and `(2, 3, e)`, from the computation for `(3, 2, 2)`, the
hypothesis `h322`. -/
theorem unsolvable_three_two (h322 : ¬ SilentSolvable 3 2 2) {e : ℕ} (he : 2 ≤ e) :
    (¬ SilentSolvable 3 2 e ∧ ¬ Solvable 3 2 e) ∧ (¬ SilentSolvable 2 3 e ∧ ¬ Solvable 2 3 e) :=
  ⟨unsolvable_of_le h322 he,
    unsolvable_of_le (fun h => h322 h.swap) he⟩

/-- Theorem C (ii), from the two computations of Proposition 6.3: for all `e ≥ 2` the types
`(2, 2, e)`, `(3, 2, e)` and `(2, 3, e)` are not solvable, neither with public nor with silent
stops. -/
theorem unsolvable_small_of_computations (h222 : ¬ SilentSolvable 2 2 2)
    (h322 : ¬ SilentSolvable 3 2 2) {e : ℕ} (he : 2 ≤ e) :
    (¬ Solvable 2 2 e ∧ ¬ Solvable 3 2 e ∧ ¬ Solvable 2 3 e) ∧
      (¬ SilentSolvable 2 2 e ∧ ¬ SilentSolvable 3 2 e ∧ ¬ SilentSolvable 2 3 e) :=
  ⟨⟨(unsolvable_two_two h222 he).2, (unsolvable_three_two h322 he).1.2,
      (unsolvable_three_two h322 he).2.2⟩,
    ⟨(unsolvable_two_two h222 he).1, (unsolvable_three_two h322 he).1.1,
      (unsolvable_three_two h322 he).2.1⟩⟩

/-- The two hypotheses are exactly what is needed: the statement of Theorem C (ii) for silent stops
holds if and only if the boxes of all hands of `(2, 2, 2)` and `(3, 2, 2)` are not in the family
for silent stops. -/
theorem unsolvable_small_iff :
    (∀ e, 2 ≤ e → ¬ SilentSolvable 2 2 e ∧ ¬ SilentSolvable 3 2 e ∧ ¬ SilentSolvable 2 3 e) ↔
      ¬ SilentSolvable 2 2 2 ∧ ¬ SilentSolvable 3 2 2 :=
  ⟨fun h => ⟨(h 2 le_rfl).1, (h 2 le_rfl).2.1⟩,
    fun h _ he => (unsolvable_small_of_computations h.1 h.2 he).2⟩

/-! ### Two remarks of the paper -/

/-- If Eve holds no card, every type of two players is solvable (Section 7.1). -/
theorem solvable_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Solvable a b 0 :=
  solvable_of_large_hands ha hb

/-- The example after Theorem B: the type `(9, 4, 5)`, in which Eve holds more cards than Bob. -/
theorem solvable_nine_four_five : Solvable 9 4 5 :=
  solvable_power (μ := 2) (t := 3) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)

end BestCard

#print axioms BestCard.goodLeaf_of_noDeal
#print axioms BestCard.InF.silent
#print axioms BestCard.InF.congr
#print axioms BestCard.InF.push
#print axioms BestCard.property_P
#print axioms BestCard.one_card_unsolvable
#print axioms BestCard.solvable_pred
#print axioms BestCard.silentSolvable_pred
#print axioms BestCard.sol_end
#print axioms BestCard.ask_core
#print axioms BestCard.sol_ask
#print axioms BestCard.mask
#print axioms BestCard.sol_mask
#print axioms BestCard.solvable_free
#print axioms BestCard.solvable_triangle
#print axioms BestCard.solvable_power
#print axioms BestCard.solvable_log
#print axioms BestCard.five_near
#print axioms BestCard.near_solvable
#print axioms BestCard.solvable_of_large_hands
#print axioms BestCard.solvable_two_two_one
#print axioms BestCard.solvable_three_two_one
#print axioms BestCard.solvable_four_three_two
#print axioms BestCard.exists_solvable_iff
#print axioms BestCard.solvable_one_iff
#print axioms BestCard.solvable_comm
#print axioms BestCard.silentSolvable_comm
#print axioms BestCard.solvable_of_le
#print axioms BestCard.silentSolvable_of_le
#print axioms BestCard.unsolvable_of_le
#print axioms BestCard.unsolvable_two_two
#print axioms BestCard.unsolvable_three_two
#print axioms BestCard.unsolvable_small_of_computations
#print axioms BestCard.unsolvable_small_iff
#print axioms BestCard.solvable_zero
#print axioms BestCard.solvable_nine_four_five

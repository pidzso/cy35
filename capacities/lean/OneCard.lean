import Mathlib

/-!
Hands of one card each, for any number of players, in the language of boxes.

A hand is a card. A box gives every player `i` a set `X i` of cards. A deal of the box gives every
player a card of the player's set, and different players get different cards. The main statement:
for at least two players and at least three cards the full box is not in the closure for two
values.
-/

open Finset

namespace OneCard

/-- A deal of the box `X`: every player gets a card of the player's set, different players
different cards. -/
def IsDeal {ι κ : Type*} (X : ι → Finset κ) (δ : ι → κ) : Prop :=
  Function.Injective δ ∧ ∀ i, δ i ∈ X i

/-- The box `X` is an `N`-leaf: its deals have values in an `N`-set, equal for two deals in which
some player has the same card, and all `N` values occur. -/
def IsLeaf {ι κ : Type*} (N : ℕ) (X : ι → Finset κ) : Prop :=
  ∃ f : (ι → κ) → Fin N,
    (∀ δ ε, IsDeal X δ → IsDeal X ε → (∃ i, δ i = ε i) → f δ = f ε) ∧
    ∀ v : Fin N, ∃ δ, IsDeal X δ ∧ f δ = v

/-- The least family of boxes that contains the `N`-leaves and the boxes without a deal and is
closed under unions in one coordinate, the other coordinates fixed. -/
inductive InClosure {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (N : ℕ) :
    (ι → Finset κ) → Prop
  | leaf {X : ι → Finset κ} : IsLeaf N X → InClosure N X
  | noDeal {X : ι → Finset κ} : (∀ δ, ¬ IsDeal X δ) → InClosure N X
  | union {X : ι → Finset κ} (i : ι) (Z Z' : Finset κ) :
      InClosure N (Function.update X i Z) → InClosure N (Function.update X i Z') →
      InClosure N (Function.update X i (Z ∪ Z'))

/-! ## Deals -/

/-- The players of `I` keep their cards of the deal `δ`, the others take their cards of `ε`. -/
theorem mix_deal {ι κ : Type*} [DecidableEq ι] {X : ι → Finset κ} {δ ε : ι → κ}
    (hδ : IsDeal X δ) (hε : IsDeal X ε) (I : Finset ι) (hI : ∀ i ∈ I, ∀ j ∉ I, ε j ≠ δ i) :
    IsDeal X (fun l => if l ∈ I then δ l else ε l) := by
  refine ⟨fun l l' h => ?_, fun l => ?_⟩
  · have h' : (if l ∈ I then δ l else ε l) = (if l' ∈ I then δ l' else ε l') := h
    by_cases hl : l ∈ I <;> by_cases hl' : l' ∈ I
    · rw [ite_eq_left hl, ite_eq_left hl'] at h'
      exact hδ.1 h'
    · rw [ite_eq_left hl, ite_eq_right hl'] at h'
      exact absurd h'.symm (hI l hl l' hl')
    · rw [ite_eq_right hl, ite_eq_left hl'] at h'
      exact absurd h' (hI l' hl' l hl)
    · rw [ite_eq_right hl, ite_eq_right hl'] at h'
      exact hε.1 h'
  · show (if l ∈ I then δ l else ε l) ∈ X l
    by_cases hl : l ∈ I
    · rw [ite_eq_left hl]
      exact hδ.2 l
    · rw [ite_eq_right hl]
      exact hε.2 l

/-- Two deals with different values: a set of players that has a member and a non-member has a
member whose card in `δ` is the card in `ε` of a non-member. -/
theorem cut {ι κ : Type*} [DecidableEq ι] {N : ℕ} {X : ι → Finset κ} {f : (ι → κ) → Fin N}
    (hf : ∀ δ ε, IsDeal X δ → IsDeal X ε → (∃ i, δ i = ε i) → f δ = f ε) {δ ε : ι → κ}
    (hδ : IsDeal X δ) (hε : IsDeal X ε) (hne : f δ ≠ f ε) (I : Finset ι) {i0 : ι} (hi0 : i0 ∈ I)
    {j0 : ι} (hj0 : j0 ∉ I) : ∃ i ∈ I, ∃ j, j ∉ I ∧ ε j = δ i := by
  by_contra hcon
  have hI : ∀ i ∈ I, ∀ j ∉ I, ε j ≠ δ i := fun i hi j hj h => hcon ⟨i, hi, j, hj, h⟩
  have hη := mix_deal hδ hε I hI
  have h1 := hf _ _ hδ hη
    ⟨i0, show δ i0 = (if i0 ∈ I then δ i0 else ε i0) from (ite_eq_left hi0).symm⟩
  have h2 := hf _ _ hη hε
    ⟨j0, show (if j0 ∈ I then δ j0 else ε j0) = ε j0 from ite_eq_right hj0⟩
  exact hne (h1.trans h2)

/-- A deal with the card of one player replaced by a card that no player holds. -/
theorem upd_deal {ι κ : Type*} [DecidableEq ι] {X : ι → Finset κ} {δ : ι → κ} (hδ : IsDeal X δ)
    {l : ι} {c : κ} (hc : c ∈ X l) (hr : ∀ j, δ j ≠ c) : IsDeal X (Function.update δ l c) := by
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · by_cases hx : x = l <;> by_cases hy : y = l
    · rw [hx, hy]
    · rw [hx, Function.update_self, Function.update_of_ne hy] at h
      exact absurd h.symm (hr y)
    · rw [hy, Function.update_self, Function.update_of_ne hx] at h
      exact absurd h (hr x)
    · rw [Function.update_of_ne hx, Function.update_of_ne hy] at h
      exact hδ.1 h
  · by_cases hx : x = l
    · rw [hx, Function.update_self]
      exact hc
    · rw [Function.update_of_ne hx]
      exact hδ.2 x

/-! ## A cycle of players -/

/-- In a cycle `σ` of all players, a player `i` and a player `j0` other than `i` and `σ i`: there
is an injective map `τ` of the players with `τ i = j0` that sends every other player `l` to `l` or
to `σ l`, the player `σ i` to itself and `j0` to `σ j0`. -/
theorem cycle_shift {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}
    (hσ : σ.IsCycleOn ((Finset.univ : Finset ι) : Set ι)) {i j0 : ι} (h1 : j0 ≠ i)
    (h2 : j0 ≠ σ i) :
    ∃ τ : ι → ι, Function.Injective τ ∧ τ i = j0 ∧ (∀ l, l ≠ i → τ l = l ∨ τ l = σ l) ∧
      τ (σ i) = σ i ∧ τ j0 = σ j0 := by
  obtain ⟨K, hK⟩ : ∃ K, K = (Finset.univ : Finset ι).card := ⟨_, rfl⟩
  have ex : ∀ l : ι, ∃ n, n < K ∧ (σ ^ n) i = l := fun l => by
    obtain ⟨n, hn, h⟩ := hσ.exists_pow_eq (Finset.mem_univ i) (Finset.mem_univ l)
    exact ⟨n, by rw [hK]; exact hn, h⟩
  choose n hn hpow using ex
  have inj : ∀ s t : ℕ, s < t + K → t < s + K → (σ ^ s) i = (σ ^ t) i → s = t := by
    intro s t hs ht h
    have hm := (hσ.pow_apply_eq_pow_apply (Finset.mem_univ i)).1 h
    rw [← hK] at hm
    rcases le_total s t with hst | hst
    · have hd := (Nat.modEq_iff_dvd' hst).1 hm
      have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hd := (Nat.modEq_iff_dvd' hst).1 hm.symm
      have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  have hni : n i = 0 :=
    inj _ _ (by have := hn i; omega) (by have := hn i; omega) (by simp [hpow i])
  have hmK := hn j0
  have hm0 : n j0 ≠ 0 := by
    intro h
    have := hpow j0
    rw [h] at this
    exact h1 (by simpa using this.symm)
  have hm1 : n j0 ≠ 1 := by
    intro h
    have := hpow j0
    rw [h, pow_one] at this
    exact h2 this.symm
  have hnσ : n (σ i) = 1 :=
    inj _ _ (by have := hn (σ i); omega) (by omega) (by rw [hpow (σ i), pow_one])
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ,
      ∀ t, g t = if t = 0 then n j0 else if t < n j0 then t else t + 1 := ⟨_, fun _ => rfl⟩
  have gb : ∀ t, t < K → 1 ≤ g t ∧ g t ≤ K := by
    intro t ht
    rw [hg]
    split_ifs <;> omega
  have ginj : ∀ s t, g s = g t → s = t := by
    intro s t h
    rw [hg s, hg t] at h
    split_ifs at h <;> omega
  refine ⟨fun l => (σ ^ g (n l)) i, ?_, ?_, ?_, ?_, ?_⟩
  · intro l l' h
    have h' : (σ ^ g (n l)) i = (σ ^ g (n l')) i := h
    have b1 := gb _ (hn l)
    have b2 := gb _ (hn l')
    have e := ginj _ _ (inj _ _ (by omega) (by omega) h')
    calc l = (σ ^ n l) i := (hpow l).symm
      _ = (σ ^ n l') i := by rw [e]
      _ = l' := hpow l'
  · show (σ ^ g (n i)) i = j0
    rw [hni, hg, ite_eq_left rfl]
    exact hpow j0
  · intro l hl
    have hnl : n l ≠ 0 := by
      intro h
      have := hpow l
      rw [h] at this
      exact hl (by simpa using this.symm)
    by_cases hlt : n l < n j0
    · left
      show (σ ^ g (n l)) i = l
      rw [hg, ite_eq_right hnl, ite_eq_left hlt]
      exact hpow l
    · right
      show (σ ^ g (n l)) i = σ l
      rw [hg, ite_eq_right hnl, ite_eq_right hlt, pow_succ', Equiv.Perm.mul_apply, hpow l]
  · show (σ ^ g (n (σ i))) i = σ i
    rw [hnσ, hg, ite_eq_right (show ¬ (1 = 0) by omega), ite_eq_left (show 1 < n j0 by omega),
      pow_one]
  · show (σ ^ g (n j0)) i = σ j0
    rw [hg, ite_eq_right hm0, ite_eq_right (lt_irrefl (n j0)), pow_succ', Equiv.Perm.mul_apply,
      hpow j0]

/-! ## The leaves for two values -/

/-- A `2`-leaf of at least two players: there are two deals `δ` and `ε` of the box that hold the
same cards, no player has the same card in both, and the set of every player consists of the
player's two cards. -/
theorem leaf_structure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (hk : 2 ≤ Fintype.card ι) {X : ι → Finset κ} (hL : IsLeaf 2 X) :
    ∃ δ ε : ι → κ, IsDeal X δ ∧ IsDeal X ε ∧ (∀ l, δ l ≠ ε l) ∧ (∀ l, ∃ j, ε j = δ l) ∧
      (∀ l, ∃ j, δ j = ε l) ∧ ∀ l, X l = {δ l, ε l} := by
  classical
  obtain ⟨f, hf, hv⟩ := hL
  obtain ⟨δ, hδ, hfδ⟩ := hv 0
  obtain ⟨ε, hε, hfε⟩ := hv 1
  have hne : f δ ≠ f ε := by
    rw [hfδ, hfε]
    decide
  have hdiff : ∀ l, δ l ≠ ε l := fun l h => hne (hf δ ε hδ hε ⟨l, h⟩)
  have two : ∀ l : ι, ∃ l', l' ≠ l := by
    intro l
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    exact exists_ne l
  -- every card of `δ` is a card of `ε`
  have pre : ∀ l, ∃ j, ε j = δ l := by
    intro l
    obtain ⟨l', hl'⟩ := two l
    obtain ⟨i, hi, j, _, h⟩ := cut hf hδ hε hne {l} (Finset.mem_singleton_self l)
      (show l' ∉ ({l} : Finset ι) by simpa using hl')
    obtain rfl := Finset.mem_singleton.1 hi
    exact ⟨j, h⟩
  -- every card of `ε` is a card of `δ`
  have suc : ∀ l, ∃ j, δ j = ε l := by
    have hsub : Finset.univ.image δ ⊆ Finset.univ.image ε := by
      intro c hc
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨j, hj⟩ := pre l
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hδ.1, Finset.card_image_of_injective _ hε.1])
    intro l
    have hl : ε l ∈ Finset.univ.image δ := by
      rw [heq]
      exact Finset.mem_image_of_mem ε (Finset.mem_univ l)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hl
    exact ⟨j, hj⟩
  choose s hs using suc
  have sinj : Function.Injective s := fun l l' h => hε.1 (by rw [← hs l, ← hs l', h])
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ι, ∀ l, σ l = s l :=
    ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 sinj), fun _ => rfl⟩
  -- the players form one cycle
  have same : ∀ x y, σ.SameCycle x y := by
    intro x y
    by_contra hy
    obtain ⟨I, hI⟩ : ∃ I : Finset ι, ∀ z, z ∈ I ↔ σ.SameCycle x z :=
      ⟨Finset.univ.filter fun z => σ.SameCycle x z, fun z => by simp⟩
    obtain ⟨i, hi, j, hj, h⟩ := cut hf hδ hε hne I
      ((hI x).2 (Equiv.Perm.SameCycle.refl σ x)) (fun h => hy ((hI y).1 h))
    apply hj
    rw [hI]
    have e : σ j = i := (hσ j).trans (hδ.1 ((hs j).trans h))
    have hi' := (hI i).1 hi
    rw [← e] at hi'
    exact Equiv.Perm.sameCycle_apply_right.1 hi'
  have hcyc : σ.IsCycleOn ((Finset.univ : Finset ι) : Set ι) :=
    ⟨by rw [Finset.coe_univ]; exact Set.bijOn_univ.2 σ.bijective, fun x _ y _ => same x y⟩
  refine ⟨δ, ε, hδ, hε, hdiff, pre, fun l => ⟨s l, hs l⟩, fun l => ?_⟩
  refine Finset.Subset.antisymm (fun c hc => ?_) (fun c hc => ?_)
  · by_contra hcn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcn
    obtain ⟨hc1, hc2⟩ := hcn
    obtain ⟨l', hl'⟩ := two l
    by_cases hr : ∃ j, δ j = c
    · -- the card `c` is held in `δ` by a player `j0`
      obtain ⟨j0, rfl⟩ := hr
      have h1 : j0 ≠ l := fun h => hc1 (by rw [h])
      have h2 : j0 ≠ σ l := fun h => hc2 (by rw [h, hσ, hs])
      obtain ⟨τ, τinj, τl, τo, τ1, τ2⟩ := cycle_shift hcyc h1 h2
      have hη : IsDeal X (fun x => δ (τ x)) := by
        refine ⟨fun x y h => τinj (hδ.1 h), fun x => ?_⟩
        show δ (τ x) ∈ X x
        by_cases hx : x = l
        · rw [hx, τl]
          exact hc
        · rcases τo x hx with h | h
          · rw [h]
            exact hδ.2 x
          · rw [h, hσ, hs]
            exact hε.2 x
      have e1 := hf _ _ hδ hη ⟨σ l, show δ (σ l) = δ (τ (σ l)) by rw [τ1]⟩
      have e2 := hf _ _ hη hε ⟨j0, show δ (τ j0) = ε j0 by rw [τ2, hσ, hs]⟩
      exact hne (e1.trans e2)
    · -- no player holds the card `c`
      have hr' : ∀ j, δ j ≠ c := fun j h => hr ⟨j, h⟩
      have hr'' : ∀ j, ε j ≠ c := fun j h => hr ⟨s j, (hs j).trans h⟩
      have d1 : IsDeal X (Function.update δ l c) := upd_deal hδ hc hr'
      have d2 : IsDeal X (Function.update ε l c) := upd_deal hε hc hr''
      have e1 := hf _ _ hδ d1 ⟨l', by rw [Function.update_of_ne hl']⟩
      have e2 := hf _ _ d1 d2 ⟨l, by rw [Function.update_self, Function.update_self]⟩
      have e3 := hf _ _ d2 hε ⟨l', by rw [Function.update_of_ne hl']⟩
      exact hne (e1.trans (e2.trans e3))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hδ.2 l
    · exact hε.2 l

/-- In a box with the structure of `leaf_structure` the set of a player `i` is determined by the
sets of the other players: it consists of the cards that lie in the set of exactly one other
player. -/
theorem coord_determined {ι κ : Type*} [DecidableEq κ] {Y : ι → Finset κ} {δ ε : ι → κ}
    (hδ : Function.Injective δ) (hε : Function.Injective ε) (hdiff : ∀ l, δ l ≠ ε l)
    (pre : ∀ l, ∃ j, ε j = δ l) (suc : ∀ l, ∃ j, δ j = ε l) (hY : ∀ l, Y l = {δ l, ε l})
    (i : ι) (c : κ) :
    c ∈ Y i ↔ ∃ l, l ≠ i ∧ c ∈ Y l ∧ ∀ l', l' ≠ i → c ∈ Y l' → l' = l := by
  have mem : ∀ (c : κ) (l : ι), c ∈ Y l ↔ c = δ l ∨ c = ε l := fun c l => by
    rw [hY l]
    simp
  constructor
  · intro hc
    rcases (mem c i).1 hc with h0 | h0
    · obtain ⟨j, hj⟩ := pre i
      have hji : j ≠ i := fun h => hdiff i (by rw [← hj, h])
      refine ⟨j, hji, (mem c j).2 (Or.inr (h0.trans hj.symm)), fun l' hl' hc' => ?_⟩
      rcases (mem c l').1 hc' with h | h
      · exact absurd (hδ (h.symm.trans h0)) hl'
      · exact hε (h.symm.trans (h0.trans hj.symm))
    · obtain ⟨j, hj⟩ := suc i
      have hji : j ≠ i := fun h => hdiff i (by rw [← hj, h])
      refine ⟨j, hji, (mem c j).2 (Or.inl (h0.trans hj.symm)), fun l' hl' hc' => ?_⟩
      rcases (mem c l').1 hc' with h | h
      · exact hδ (h.symm.trans (h0.trans hj.symm))
      · exact absurd (hε (h.symm.trans h0)) hl'
  · rintro ⟨l, hli, hc, huniq⟩
    rcases (mem c l).1 hc with h0 | h0
    · obtain ⟨j, hj⟩ := pre l
      have hjl : j ≠ l := fun h => hdiff l (by rw [← hj, h])
      have hcj : c ∈ Y j := (mem c j).2 (Or.inr (h0.trans hj.symm))
      by_cases hji : j = i
      · rw [← hji]
        exact hcj
      · exact absurd (huniq j hji hcj) hjl
    · obtain ⟨j, hj⟩ := suc l
      have hjl : j ≠ l := fun h => hdiff l (by rw [← hj, h])
      have hcj : c ∈ Y j := (mem c j).2 (Or.inl (h0.trans hj.symm))
      by_cases hji : j = i
      · rw [← hji]
        exact hcj
      · exact absurd (huniq j hji hcj) hjl

/-! ## Unions -/

theorem deal_update_mono {ι κ : Type*} [DecidableEq ι] {X : ι → Finset κ} {i : ι}
    {Z W : Finset κ} (hZW : Z ⊆ W) {η : ι → κ} (h : IsDeal (Function.update X i Z) η) :
    IsDeal (Function.update X i W) η := by
  refine ⟨h.1, fun l => ?_⟩
  have hl := h.2 l
  by_cases e : l = i
  · rw [e, Function.update_self] at hl ⊢
    exact hZW hl
  · rw [Function.update_of_ne e] at hl ⊢
    exact hl

theorem deal_update_union {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {X : ι → Finset κ}
    {i : ι} {Z Z' : Finset κ} {η : ι → κ} (h : IsDeal (Function.update X i (Z ∪ Z')) η) :
    IsDeal (Function.update X i Z) η ∨ IsDeal (Function.update X i Z') η := by
  have hi := h.2 i
  rw [Function.update_self, Finset.mem_union] at hi
  have key : ∀ W : Finset κ, η i ∈ W → IsDeal (Function.update X i W) η := by
    intro W hW
    refine ⟨h.1, fun l => ?_⟩
    have hl := h.2 l
    by_cases e : l = i
    · rw [e, Function.update_self]
      exact hW
    · rw [Function.update_of_ne e] at hl ⊢
      exact hl
  exact hi.imp (key Z) (key Z')

theorem leaf_of_same_deals {ι κ : Type*} {N : ℕ} {Y Y' : ι → Finset κ} (L : IsLeaf N Y)
    (h1 : ∀ θ, IsDeal Y θ → IsDeal Y' θ) (h2 : ∀ θ, IsDeal Y' θ → IsDeal Y θ) : IsLeaf N Y' := by
  obtain ⟨f, hf, hv⟩ := L
  refine ⟨f, fun δ ε hδ hε h => hf δ ε (h2 δ hδ) (h2 ε hε) h, fun v => ?_⟩
  obtain ⟨δ, hδ, e⟩ := hv v
  exact ⟨δ, h1 δ hδ, e⟩

/-- Two `2`-leaves that differ only in the set of one player are equal. -/
theorem leaf_coord_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (hk : 2 ≤ Fintype.card ι) {X : ι → Finset κ} {i : ι} {Z Z' : Finset κ}
    (L1 : IsLeaf 2 (Function.update X i Z)) (L2 : IsLeaf 2 (Function.update X i Z')) :
    Z = Z' := by
  obtain ⟨δ, ε, hδ, hε, hdiff, pre, suc, hY⟩ := leaf_structure hk L1
  obtain ⟨δ', ε', hδ', hε', hdiff', pre', suc', hY'⟩ := leaf_structure hk L2
  have a1 := fun c => coord_determined hδ.1 hε.1 hdiff pre suc hY i c
  have a2 := fun c => coord_determined hδ'.1 hε'.1 hdiff' pre' suc' hY' i c
  have r : ∀ (W : Finset κ) (l : ι), l ≠ i → Function.update X i W l = X l :=
    fun W l hl => Function.update_of_ne hl _ _
  have tr : ∀ (W W' : Finset κ) (c : κ),
      (∃ l, l ≠ i ∧ c ∈ Function.update X i W l ∧
        ∀ l', l' ≠ i → c ∈ Function.update X i W l' → l' = l) →
      ∃ l, l ≠ i ∧ c ∈ Function.update X i W' l ∧
        ∀ l', l' ≠ i → c ∈ Function.update X i W' l' → l' = l := by
    rintro W W' c ⟨l, hl, hc, hu⟩
    refine ⟨l, hl, ?_, fun l' hl' hc' => hu l' hl' ?_⟩
    · rw [r W' l hl]
      rw [r W l hl] at hc
      exact hc
    · rw [r W l' hl']
      rw [r W' l' hl'] at hc'
      exact hc'
  ext c
  have b1 := a1 c
  have b2 := a2 c
  rw [Function.update_self] at b1 b2
  rw [b1, b2]
  exact ⟨tr Z Z' c, tr Z' Z c⟩

/-- For at least two players every box of the closure for two values that has a deal is a
`2`-leaf. -/
theorem closure_leaf {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (hk : 2 ≤ Fintype.card ι) {Y : ι → Finset κ} (h : InClosure 2 Y) (hd : ∃ δ, IsDeal Y δ) :
    IsLeaf 2 Y := by
  induction h with
  | leaf h => exact h
  | noDeal h =>
    obtain ⟨δ, hδ⟩ := hd
    exact absurd hδ (h δ)
  | @union X i Z Z' _ _ ih1 ih2 =>
    obtain ⟨η, hη⟩ := hd
    by_cases h1 : ∃ δ, IsDeal (Function.update X i Z) δ
    · by_cases h2 : ∃ δ, IsDeal (Function.update X i Z') δ
      · have L1 := ih1 h1
        have e : Z = Z' := leaf_coord_eq hk L1 (ih2 h2)
        rw [← e, Finset.union_self]
        exact L1
      · exact leaf_of_same_deals (ih1 h1)
          (fun θ hθ => deal_update_mono Finset.subset_union_left hθ)
          (fun θ hθ => (deal_update_union hθ).resolve_right fun h => h2 ⟨θ, h⟩)
    · have h2 : ∃ δ, IsDeal (Function.update X i Z') δ :=
        ⟨η, (deal_update_union hη).resolve_left fun h => h1 ⟨η, h⟩⟩
      exact leaf_of_same_deals (ih2 h2)
        (fun θ hθ => deal_update_mono Finset.subset_union_right hθ)
        (fun θ hθ => (deal_update_union hθ).resolve_left fun h => h1 ⟨θ, h⟩)

/-! ## The full box -/

/-- At least two players with one card each, a deck of at least three cards and at least as many
cards as players: the full box is not in the closure for two values. -/
theorem full_box_not_in_closure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hk : 2 ≤ Fintype.card ι) (hkd : Fintype.card ι ≤ Fintype.card κ)
    (hd : 3 ≤ Fintype.card κ) :
    ¬ InClosure 2 (fun _ : ι => (Finset.univ : Finset κ)) := by
  intro h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hkd
  have L := closure_leaf hk h ⟨e, e.injective, fun _ => Finset.mem_univ _⟩
  obtain ⟨δ, ε, _, _, _, _, _, hY⟩ := leaf_structure hk L
  obtain ⟨l⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h1 : (Finset.univ : Finset κ) = {δ l, ε l} := hY l
  have h2 : (Finset.univ : Finset κ).card ≤ 2 := by
    rw [h1]
    exact Finset.card_le_two
  rw [Finset.card_univ] at h2
  omega

/-- The same for `k` players and a deck of `d` cards, `2 ≤ k ≤ d` and `d ≥ 3`. -/
theorem ones {k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) (hd : 3 ≤ d) :
    ¬ InClosure 2 (fun _ : Fin k => (Finset.univ : Finset (Fin d))) :=
  full_box_not_in_closure (by simpa using hk) (by simpa using hkd) (by simpa using hd)

/-- Two players with one card each and a deck of two cards: the full box is a `2`-leaf. -/
theorem ones_two_cards : InClosure 2 (fun _ : Fin 2 => (Finset.univ : Finset (Fin 2))) := by
  refine .leaf ⟨fun δ => δ 0, ?_, fun v => ⟨fun i => v + i,
    ⟨fun x y h => ?_, fun _ => Finset.mem_univ _⟩, ?_⟩⟩
  · rintro δ ε hδ hε ⟨i, hi⟩
    have a := hδ.1.ne (show (0 : Fin 2) ≠ 1 by decide)
    have b := hε.1.ne (show (0 : Fin 2) ≠ 1 by decide)
    have key : ∀ x y z w : Fin 2, x ≠ y → z ≠ w → y = w → x = z := by decide
    fin_cases i
    · exact hi
    · exact key _ _ _ _ a b hi
  · exact add_left_cancel h
  · show v + 0 = v
    exact add_zero v

end OneCard

#print axioms OneCard.cycle_shift
#print axioms OneCard.leaf_structure
#print axioms OneCard.closure_leaf
#print axioms OneCard.full_box_not_in_closure
#print axioms OneCard.ones
#print axioms OneCard.ones_two_cards

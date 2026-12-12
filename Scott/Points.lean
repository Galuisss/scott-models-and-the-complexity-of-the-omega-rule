module

public import Scott.Base
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! Finite meet tests extract compact elements from a Scott-continuous right adjoint. -/

namespace Scott

universe u

open scoped Classical

variable {L : Type u} [CompleteLattice L]

private def passes (x q : L) (E : Finset L) (t : L) : Prop :=
  t ≤ x ∧ ∀ v ∈ E, t ≤ v ∨ t ⊓ v ≤ q

private theorem passes_down {x q t s : L} {E : Finset L} (ht : passes x q E t)
    (hst : s ≤ t) : passes x q E s := by
  refine ⟨hst.trans ht.1, fun v hv => ?_⟩
  exact (ht.2 v hv).imp (hst.trans ·) ((inf_le_inf_right v hst).trans ·)

/-- Shrink a witness by meets, retaining all tests it has already passed. -/
private theorem passes_refine {x q t : L} (E : Finset L) (ht : t ≤ x) (hq : ¬ t ≤ q) :
    ∃ k ≤ t, ¬ k ≤ q ∧ passes x q E k := by
  induction E using Finset.induction with
  | empty => exact ⟨t, le_rfl, hq, ht, by simp⟩
  | @insert v E _ ih =>
    obtain ⟨k, hkt, hk, hE⟩ := ih
    by_cases h : k ⊓ v ≤ q
    · refine ⟨k, hkt, hk, hE.1, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact .inr h
      · exact hE.2 w hw
    · have he : passes x q E (k ⊓ v) := passes_down hE inf_le_left
      refine ⟨k ⊓ v, inf_le_left.trans hkt, h, he.1, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact .inl inf_le_right
      · exact he.2 w hw

private theorem passes_lub (hm : ∀ v : L, ScottContinuous (fun t : L => t ⊓ v))
    {x q a : L} {E : Finset L} {s : Set L} (hne : s.Nonempty)
    (hd : DirectedOn (· ≤ ·) s) (ha : IsLUB s a) (hs : ∀ t ∈ s, passes x q E t) :
    passes x q E a := by
  refine ⟨ha.2 (fun t ht => (hs t ht).1), ?_⟩
  intro v hv
  by_cases h : a ≤ v
  · exact .inl h
  have hex : ∃ z ∈ s, ¬ z ≤ v := by
    by_contra! he
    exact h (ha.2 he)
  obtain ⟨z, hz, hnv⟩ := hex
  refine .inr ((hm v hne hd ha).2 ?_)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨b, hb, htb, hzb⟩ := hd t ht z hz
  exact (inf_le_inf_right v htb).trans
    ((hs b hb).2 v hv |>.resolve_left (fun hbv => hnv (hzb.trans hbv)))

private noncomputable def meetTest (hm : ∀ v : L, ScottContinuous (fun t : L => t ⊓ v))
    (x q : L) (E : Finset L) : SC L L := by
  refine ⟨fun t => if passes x q E t then q else ⊤, ?_⟩
  intro s hne hd a ha
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    dsimp only
    by_cases h : passes x q E a
    · rw [ite_eq_left h, ite_eq_left (passes_down h (ha.1 ht))]
    · rw [ite_eq_right h]
      exact le_top
  · intro b hb
    dsimp only
    by_cases h : passes x q E a
    · obtain ⟨t, ht⟩ := hne
      have ht' := hb (Set.mem_image_of_mem _ ht)
      rw [ite_eq_left (passes_down h (ha.1 ht))] at ht'
      rwa [ite_eq_left h]
    · have hex : ∃ t ∈ s, ¬ passes x q E t := by
        by_contra! he
        exact h (passes_lub hm hne hd ha he)
      obtain ⟨t, ht, hnt⟩ := hex
      have ht' := hb (Set.mem_image_of_mem _ ht)
      rw [ite_eq_right hnt] at ht'
      rwa [ite_eq_right h]

private theorem meetTest_mono (hm : ∀ v : L, ScottContinuous (fun t : L => t ⊓ v))
    (x q : L) : Monotone (meetTest hm x q) := by
  intro E F hEF t
  change (if passes x q E t then q else ⊤) ≤ if passes x q F t then q else ⊤
  by_cases h : passes x q F t
  · have he : passes x q E t := ⟨h.1, fun v hv => h.2 v (hEF hv)⟩
    rw [ite_eq_left h, ite_eq_left he]
  · rw [ite_eq_right h]
    exact le_top

private theorem compact_of_all_tests {k q : L} (hk : ¬ k ≤ q)
    (h : ∀ v, k ≤ v ∨ k ⊓ v ≤ q)
    (hm : ∀ v : L, ScottContinuous (fun t : L => t ⊓ v)) : IsCompactElement k := by
  intro s a hne hd ha hka
  by_contra! hn
  apply hk
  have haq : a ⊓ k ≤ q := by
    refine (hm k hne hd ha).2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (inf_comm v k).le.trans ((h v).resolve_left (hn v hv))
  exact (le_inf hka le_rfl).trans haq

variable (Γ : SC L L → L) (hΓ : ScottContinuous Γ)
  (hiff : ∀ (f : SC L L) (a : L), a ≤ Γ f ↔ ∀ z, a ⊓ z ≤ f.val z)
  (hmeet : ∀ v : L, ScottContinuous (fun t : L => t ⊓ v))

include hiff in
private theorem test_bound (x q : L) (E : Finset L) :
    Γ (meetTest hmeet x q E) ⊓ x ≤ q := by
  by_contra h
  obtain ⟨k, hk, hn, he⟩ := passes_refine E inf_le_right h
  have b := (hiff (meetTest hmeet x q E) _).mp le_rfl k
  apply hn
  have hle := (le_inf (hk.trans inf_le_left) le_rfl).trans b
  change k ≤ if passes x q E k then q else ⊤ at hle
  rwa [ite_eq_left he] at hle

include hΓ hiff hmeet in
theorem compact_separator {x q : L} (hx : ¬ x ≤ q) :
    ∃ k : L, IsCompactElement k ∧ k ≤ x ∧ ¬ k ≤ q := by
  by_contra hn
  let f := meetTest hmeet x q
  let g := meetTest hmeet (x ⊓ q) q ∅
  have hf : IsLUB (Set.range f) g := by
    constructor
    · rintro _ ⟨E, rfl⟩ t
      change (if passes x q E t then q else ⊤) ≤ if passes (x ⊓ q) q ∅ t then q else ⊤
      by_cases h : passes (x ⊓ q) q ∅ t
      · have he : passes x q E t :=
          ⟨h.1.trans inf_le_left, fun v _ => .inr (inf_le_left.trans (h.1.trans inf_le_right))⟩
        rw [ite_eq_left h, ite_eq_left he]
      · rw [ite_eq_right h]
        exact le_top
    · intro b hb t
      have ht (E : Finset L) :
          (if passes x q E t then q else ⊤) ≤ b.val t :=
        (show (f E).val ≤ b.val from hb (Set.mem_range_self E)) t
      change (if passes (x ⊓ q) q ∅ t then q else ⊤) ≤ b.val t
      by_cases h : passes (x ⊓ q) q ∅ t
      · rw [ite_eq_left h]
        have he : passes x q ∅ t := ⟨h.1.trans inf_le_left, by simp⟩
        simpa only [ite_eq_left he] using ht ∅
      · rw [ite_eq_right h]
        have hex : ∃ E : Finset L, ¬ passes x q E t := by
          by_contra! hpass
          have htx := (hpass ∅).1
          have htq : ¬ t ≤ q := fun hq => h ⟨le_inf htx hq, by simp⟩
          have htall : ∀ v, t ≤ v ∨ t ⊓ v ≤ q :=
            fun v => (hpass {v}).2 v (Finset.mem_singleton_self v)
          exact hn ⟨t, compact_of_all_tests htq htall hmeet, htx, htq⟩
        obtain ⟨E, hE⟩ := hex
        simpa only [ite_eq_right hE] using ht E
  have hdir : DirectedOn (· ≤ ·) (Set.range f) :=
    (meetTest_mono hmeet x q).directed_le.directedOn_range
  have hbound : Γ g ⊓ x ≤ q := by
    refine ((hΓ.comp (hmeet x)) (Set.range_nonempty f) hdir hf).2 ?_
    rintro _ ⟨_, ⟨E, rfl⟩, rfl⟩
    exact test_bound Γ hiff hmeet x q E
  have hg : x ≤ Γ g := by
    refine (hiff _ _).mpr fun t => ?_
    change x ⊓ t ≤ if passes (x ⊓ q) q ∅ t then q else ⊤
    split
    · next h => exact inf_le_right.trans (h.1.trans inf_le_right)
    · exact le_top
  exact hx ((le_inf hg le_rfl).trans hbound)

include hΓ hiff hmeet in
theorem compact_gen (q : L) (hq : q < ⊤) :
    ∃ k : L, IsCompactElement k ∧ ¬ k ≤ q := by
  obtain ⟨k, hk, _, hn⟩ := compact_separator Γ hΓ hiff hmeet hq.not_ge
  exact ⟨k, hk, hn⟩

include hΓ hiff hmeet in
theorem compactly_generated : IsCompactlyGenerated L := by
  refine ⟨fun x => ⟨{k : L | IsCompactElement k ∧ k ≤ x}, fun _ h => h.1,
    fun _ h => h.2, ?_⟩⟩
  intro q hq
  by_contra hx
  obtain ⟨k, hk, hkx, hn⟩ := compact_separator Γ hΓ hiff hmeet hx
  exact hn (hq (show IsCompactElement k ∧ k ≤ x from ⟨hk, hkx⟩))

private noncomputable def finiteCut (E : Finset L) : SC L L := by
  let S := fun t : L => {k : L | k ∈ E ∧ IsCompactElement k ∧ k ≤ t}
  refine ⟨fun t => sSup (S t), ?_⟩
  intro s hne hd a ha
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    exact sSup_le_sSup (fun k hk => ⟨hk.1, hk.2.1, hk.2.2.trans (ha.1 ht)⟩)
  · intro b hb
    refine sSup_le ?_
    intro k hk
    obtain ⟨t, ht, hkt⟩ := hk.2.1 s a hne hd ha hk.2.2
    exact (le_sSup (s := S t) (a := k) ⟨hk.1, hk.2.1, hkt⟩).trans
      (hb (Set.mem_image_of_mem _ ht))

private theorem finiteCut_lub [IsCompactlyGenerated L] :
    IsLUB (Set.range (finiteCut (L := L))) (⟨id, ScottContinuous.id⟩ : SC L L) := by
  constructor
  · rintro _ ⟨E, rfl⟩ t
    exact sSup_le fun _ h => h.2.2
  · intro b hb t
    change t ≤ b.val t
    refine le_iff_forall_isCompactElement.mpr fun k hk hkt => ?_
    have hx : (finiteCut {k}).val ≤ b.val := hb (Set.mem_range_self {k})
    refine le_trans ?_ (hx t)
    exact le_sSup (s := {i : L | i ∈ ({k} : Finset L) ∧ IsCompactElement i ∧ i ≤ t})
      ⟨Finset.mem_singleton_self k, hk, hkt⟩

private theorem finiteCut_mono : Monotone (finiteCut (L := L)) := by
  intro E F hEF t
  exact sSup_le_sSup fun k hk => ⟨hEF hk.1, hk.2⟩

include hΓ hiff hmeet in
theorem finite_of_top_compact (ht : IsCompactElement (⊤ : L)) : Finite L := by
  have : IsCompactlyGenerated L := compactly_generated Γ hΓ hiff hmeet
  have hdir := (finiteCut_mono (L := L)).directed_le.directedOn_range
  have hne := Set.range_nonempty (finiteCut (L := L))
  have hlut := hΓ hne hdir finiteCut_lub
  have htop : (⊤ : L) ≤ Γ ⟨id, ScottContinuous.id⟩ :=
    (hiff _ _).mpr (fun _ => inf_le_right)
  obtain ⟨_, ⟨_, ⟨E, rfl⟩, rfl⟩, hE⟩ :=
    ht _ _ (hne.image Γ) (hdir.mono_comp hΓ.monotone) hlut htop
  have hid (t : L) : t ≤ (finiteCut E).val t :=
    (le_inf le_top le_rfl).trans ((hiff _ _).mp hE t)
  let code := fun t : L => {k : E | k.val ≤ t}
  have reflect {t u : L} (he : code t = code u) : t ≤ u := by
    refine (hid t).trans (sSup_le ?_)
    intro k hk
    have htk : (⟨k, hk.1⟩ : E) ∈ code t := hk.2.2
    exact (show (⟨k, hk.1⟩ : E) ∈ code u from he ▸ htk)
  exact Finite.of_injective code fun _ _ h => le_antisymm (reflect h) (reflect h.symm)

end Scott

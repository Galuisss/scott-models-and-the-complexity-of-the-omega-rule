module

public import Scott.Maps
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

/-! Bounded joins of common idempotent lower bounds. -/

namespace Scott.Core

open Set
open scoped Classical

universe u

variable {D : Type u} [CompletePartialOrder D] {M : Model D} (C : Core M)

private def failures (S : Set D) (x : D) : Set D :=
  {t ∈ upperBounds S | ¬ x ≤ t}

/-- Pick the first violated upper bound in a fixed well-order, defaulting to b. -/
private noncomputable def first (S : Set D) (b x : D) : D :=
  if h : (failures S x).Nonempty then
    WellOrderingRel.isWellOrder.wf.min (failures S x) h
  else b

private lemma first_mem {S : Set D} {b : D} (hb : b ∈ upperBounds S) (x : D) :
    first S b x ∈ upperBounds S := by
  unfold first
  split
  · next h => exact (WellOrderingRel.isWellOrder.wf.min_mem _ h).1
  · exact hb

private lemma first_ok {S : Set D} {b x : D} (h : x ≤ first S b x) :
    x ∈ lowerBounds (upperBounds S) := by
  intro y hy
  by_contra hxy
  have hne : (failures S x).Nonempty := ⟨y, hy, hxy⟩
  rw [first, dite_eq_left hne] at h
  exact (WellOrderingRel.isWellOrder.wf.min_mem _ hne).2 h

private lemma first_const {S : Set D} {b x : D}
    (hx : x ∈ lowerBounds (upperBounds S)) : first S b x = b := by
  exact dite_eq_right fun ⟨_, hu, hn⟩ => hn (hx hu)

private lemma first_stable {S : Set D} {b x y : D} (hb : b ∈ upperBounds S)
    (hxy : x ≤ y) (h : ¬ x ≤ first S b y) :
    first S b x = first S b y := by
  have hyx : first S b y ∈ failures S x := ⟨first_mem hb _, h⟩
  have hx : (failures S x).Nonempty := ⟨_, hyx⟩
  have hy : (failures S y).Nonempty :=
    ⟨_, hyx.1, fun h' => h (hxy.trans h')⟩
  have hm : first S b x ∈ failures S x := by
    rw [first, dite_eq_left hx]
    exact WellOrderingRel.isWellOrder.wf.min_mem _ _
  have hxy' : first S b x ∈ failures S y :=
    ⟨hm.1, fun h' => hm.2 (hxy.trans h')⟩
  rcases trichotomous_of WellOrderingRel (first S b x) (first S b y) with hlt|heq|hgt
  · rw [show first S b y = _ from dite_eq_left hy] at hlt
    exact (WellOrderingRel.isWellOrder.wf.not_lt_min _ hxy' hlt).elim
  · exact heq
  · rw [show first S b x = _ from dite_eq_left hx] at hgt
    exact (WellOrderingRel.isWellOrder.wf.not_lt_min _ hyx hgt).elim

private noncomputable def trial (M : Model D) (S : Set D) (b x : D) : D :=
  M.app (M.app b (first S b x)) x

private lemma trial_rule {S : Set D} {b : D} (hb : b ∈ C.A) (x : D) :
    IsGreatest {z | z ∈ C.A ∧ z ≤ b ∧ z ≤ first S b x ∧ z ≤ x}
      (trial M S b x) := by
  have h := C.row hb (first S b x)
  have g := C.row h.1.1 x
  exact ⟨⟨g.1.1, g.1.2.1.trans h.1.2.1, g.1.2.1.trans h.1.2.2, g.1.2.2⟩,
    fun _ hz => g.2 ⟨hz.1, h.2 ⟨hz.1, hz.2.1, hz.2.2.1⟩, hz.2.2.2⟩⟩

private lemma trial_cont {S : Set D} {b : D} (hb : b ∈ C.A) (hub : b ∈ upperBounds S) :
    ScottContinuous (trial M S b) := by
  intro d hd hdir y hlub
  obtain ⟨v, hv, hstable⟩ : ∃ v ∈ d, ∀ z ∈ d, v ≤ z → first S b z = first S b y := by
    by_cases h : y ≤ first S b y
    · obtain ⟨v, hv⟩ := hd
      have hy := first_ok h
      exact ⟨v, hv, fun _ hz _ => (first_const fun _ ht => (hlub.1 hz).trans (hy ht)).trans
        (first_const hy).symm⟩
    · obtain ⟨v, hv, hn⟩ : ∃ v ∈ d, ¬ v ≤ first S b y := by
        by_contra! he
        exact h (hlub.2 fun _ hz => he _ hz)
      exact ⟨v, hv, fun _ hz hvz => first_stable hub (hlub.1 hz) fun h' => hn (hvz.trans h')⟩
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    have hxy := hlub.1 hx
    have g := (C.trial_rule (S := S) hb x).1
    refine (C.trial_rule hb y).2 ⟨g.1, g.2.1, ?_, g.2.2.2.trans hxy⟩
    by_cases h : x ≤ first S b y
    · exact g.2.2.2.trans h
    · rw [← first_stable hub hxy h]
      exact g.2.2.1
  · intro u hu
    apply ((M.F (M.app b (first S b y))).property hd hdir hlub).2
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hxz, hvz⟩ := hdir x hx v hv
    have h := hu (mem_image_of_mem (trial M S b) hz)
    rw [trial, hstable z hz hvz] at h
    exact (M.app_mono le_rfl hxz).trans h

/-- A family bounded in the core has a least upper bound even in the ambient order. -/
theorem bounded_lub {S : Set D} (hs : S ⊆ C.A) {b : D}
    (hb : b ∈ C.A) (hub : b ∈ upperBounds S) : ∃ c ∈ C.A, IsLUB S c := by
  let f : SC D D := ⟨trial M S b, C.trial_cont hb hub⟩
  have h : ∀ a ∈ S, M.F a ≤ f := by
    intro a ha x
    obtain ⟨ht, hta, htx⟩ := (C.row (hs ha) x).1
    exact (C.trial_rule hb x).2
      ⟨ht, hta.trans (hub ha), hta.trans (first_mem hub x ha), htx⟩
  obtain ⟨x, hu, hx⟩ := C.fix S hs f h
  have ht := (C.trial_rule (S := S) hb x).1
  change trial M S b x = x at hx
  rw [hx] at ht
  exact ⟨x, ht.1, hu, first_ok ht.2.2.1⟩

end Scott.Core

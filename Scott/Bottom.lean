module

public import Scott.LowerPair

@[expose] public section

namespace Scott.ReprOrder

universe u
open Set
open scoped Classical
variable {X : Type u} [PartialOrder X] (R : ReprOrder X)
include R

theorem common_trans {a b c : X} (ha : Common a b) (hb : Common b c) : Common a c := by
  obtain ⟨x, hxa, hxb⟩ := ha
  obtain ⟨y, hyb, hyc⟩ := hb
  obtain ⟨z, hzx, hzy⟩ := R.common_of_upper hxb hyb
  exact ⟨z, hzx.trans hxa, hzy.trans hyc⟩

theorem common (a b : X) : Common a b := by
  by_contra hn
  let f := fun x => if Common a x then b else a
  have invariant {x y : X} (h : x ≤ y) : f x = f y := by
    have he : Common a x ↔ Common a y :=
      ⟨fun g => R.common_trans g ⟨x, le_rfl, h⟩, fun g => R.common_trans g ⟨x, h, le_rfl⟩⟩
    simp [f, he]
  have hf : ScottContinuous f := by
    intro d hd _ x hx
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      exact (invariant (hx.1 hz)).le
    · intro t ht
      obtain ⟨z, hz⟩ := hd
      exact (invariant (hx.1 hz)).ge.trans (ht (mem_image_of_mem _ hz))
  obtain ⟨z, hz⟩ := R.fixed ⟨f, hf⟩
  change f z = z at hz
  unfold f at hz
  split at hz
  · next h => exact hn (hz ▸ h)
  · next h => exact h ⟨a, le_rfl, hz.le⟩

/-- Failure of a lower bound for a chain yields a continuous fixed-point-free map:
choose the first failed constraint in an auxiliary well-order. -/
theorem chain_bddBelow (c : Set X) (hc : IsChain (· ≥ ·) c) : BddBelow c := by
  by_contra h
  let bad := fun x : X => {y ∈ c | ¬ x ≤ y}
  have ne (x : X) : (bad x).Nonempty := by
    by_contra hn
    exact h ⟨x, fun y hy => by_contra fun e => hn ⟨y, hy, e⟩⟩
  let f := fun x : X => WellOrderingRel.isWellOrder.wf.min (bad x) (ne x)
  have mem (x : X) : f x ∈ c ∧ ¬ x ≤ f x := WellOrderingRel.isWellOrder.wf.min_mem (bad x) (ne x)
  have stable {x y : X} (hxy : x ≤ y) (hm : ¬ x ≤ f y) : f x = f y := by
    rcases trichotomous_of WellOrderingRel (f x) (f y) with e | e | e
    · have hx : f x ∈ bad y := ⟨(mem _).1, fun hh => (mem _).2 (hxy.trans hh)⟩
      exact (WellOrderingRel.isWellOrder.wf.not_lt_min _ hx e).elim
    · exact e
    · have hy : f y ∈ bad x := ⟨(mem _).1, hm⟩
      exact (WellOrderingRel.isWellOrder.wf.not_lt_min _ hy e).elim
  have mono : Monotone f := by
    intro x y hxy
    by_cases ht : x ≤ f y
    · exact (hc.total (mem x).1 (mem y).1).resolve_left
        (fun hh => (mem x).2 (ht.trans hh))
    exact (stable hxy ht).le
  have sc : ScottContinuous f := by
    intro d _ _ x hx
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      exact mono (hx.1 hz)
    · intro b hb
      have hmiss : ∃ z ∈ d, ¬ z ≤ f x := by
        by_contra! h'
        exact (mem _).2 (hx.2 (fun _ hz => h' _ hz))
      obtain ⟨z, hz, hm⟩ := hmiss
      exact (stable (hx.1 hz) hm).ge.trans (hb (mem_image_of_mem _ hz))
  obtain ⟨x, he⟩ := R.fixed ⟨f, sc⟩
  exact (mem x).2 he.ge

theorem hasBottom : ∃ x : X, ∀ y, x ≤ y := by
  obtain ⟨x, hx⟩ := zorn_ge R.chain_bddBelow
  refine ⟨x, fun y => ?_⟩
  obtain ⟨z, hzx, hzy⟩ := R.common x y
  exact (hx hzx).trans hzy

end Scott.ReprOrder

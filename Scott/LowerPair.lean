module

public import Scott.Maps
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

/-! Reflexive objects with a monotone choice of codes have least elements.
The upper cone used below need not have a distinguished bottom. -/

namespace Scott
open Set
universe u

structure ReprOrder (X : Type u) [PartialOrder X] where
  app : X → X → X
  mono : ∀ {a b c d}, a ≤ b → c ≤ d → app a c ≤ app b d
  lam : SC X X → X
  lam_mono : Monotone lam
  beta : ∀ (f : SC X X) x, app (lam f) x = f.val x
  fixed : ∀ f : SC X X, ∃ x, f.val x = x

namespace ReprOrder
variable {X : Type u} [PartialOrder X]

def Common (a b : X) : Prop := ∃ x, x ≤ a ∧ x ≤ b

private theorem Common.symm {a b : X} (h : Common a b) : Common b a := by
  obtain ⟨x, ha, hb⟩ := h
  exact ⟨x, hb, ha⟩

private def cone (s : Set X) := {x | ∃ a ∈ s, x ≤ a}

private theorem below {x y : X} {s : Set X} (h : x ≤ y) (hy : y ∈ cone s) : x ∈ cone s := by
  obtain ⟨a, ha, hy⟩ := hy
  exact ⟨a, ha, h.trans hy⟩

private theorem exitCone {s d : Set X} {x : X}
    (sep : ∀ a ∈ s, ∀ b ∈ s, Common a b → a = b)
    (hn : d.Nonempty) (hd : DirectedOn (· ≤ ·) d)
    (hx : IsLUB d x) (out : x ∉ cone s) : ∃ y ∈ d, y ∉ cone s := by
  by_contra! h
  obtain ⟨y, hy⟩ := hn
  obtain ⟨a, ha, hya⟩ := h y hy
  refine out ⟨a, ha, hx.2 ?_⟩
  intro z hz
  obtain ⟨w, hw, hyw, hzw⟩ := hd _ hy _ hz
  obtain ⟨b, hb, hwb⟩ := h w hw
  rw [sep a ha b hb ⟨y, hya, hyw.trans hwb⟩]
  exact hzw.trans hwb

open Classical in
private noncomputable def tint (s : Set X) (c d w y x : X) :=
  if x ∈ cone s then d else if x ≤ y then c else w

private theorem tint_cont (s : Set X) (c d w y : X)
    (hc : c ≤ w) (hd : d ≤ w)
    (sep : ∀ a ∈ s, ∀ b ∈ s, Common a b → a = b)
    (out : ∀ z : X, z ≤ y → z ∉ cone s) :
    ScottContinuous (tint s c d w y) := by
  have hm : Monotone (tint s c d w y) := by
    intro a b h
    by_cases hb : b ∈ cone s
    · simp [tint, hb, below h hb]
    by_cases hy : b ≤ y
    · simp [tint, hb, hy, h.trans hy, out a (h.trans hy)]
    simp only [tint, hb, hy, ite_false]
    split
    · exact hd
    split
    · exact hc
    exact le_rfl
  intro t hn ht x hx
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hm (hx.1 hz)
  intro b hb
  suffices ∃ z ∈ t, tint s c d w y z = tint s c d w y x by
    obtain ⟨z, hz, he⟩ := this
    exact he ▸ hb (mem_image_of_mem _ hz)
  by_cases h : x ∈ cone s
  · obtain ⟨z, hz⟩ := hn
    exact ⟨z, hz, by simp [tint, h, below (hx.1 hz) h]⟩
  obtain ⟨z, hz, hzs⟩ := exitCone sep hn ht hx h
  by_cases hxy : x ≤ y
  · exact ⟨z, hz, by simp [tint, h, hzs, hxy, (hx.1 hz).trans hxy]⟩
  have hex : ∃ a ∈ t, ¬ a ≤ y := by
    by_contra! hh
    exact hxy (hx.2 (fun _ ha => hh _ ha))
  obtain ⟨a, ha, hay⟩ := hex
  obtain ⟨r, hr, hzr, har⟩ := ht _ hz _ ha
  exact ⟨r, hr, by simp [tint, h, hxy, show r ∉ cone s from fun e => hzs (below hzr e),
    show ¬ r ≤ y from fun e => hay (har.trans e)]⟩

variable (R : ReprOrder X)
include R

/-- A diagonal against a maximal family of disjoint lower cones. -/
theorem common_of_upper {c d w : X} (hc : c ≤ w) (hd : d ≤ w) : Common c d := by
  classical
  by_contra bad
  let good : Set (Set X) := {s | (∀ a ∈ s, R.app a a = c) ∧
    (∀ a ∈ s, ∀ b ∈ s, Common a b → a = b)}
  obtain ⟨s, hs, maximal⟩ := zorn_subset good (by
    intro chain hchain comparable
    refine ⟨⋃₀ chain, ⟨?_, ?_⟩, fun t ht _ ha => ⟨t, ht, ha⟩⟩
    · rintro a ⟨t, ht, ha⟩
      exact (hchain ht).1 a ha
    · rintro a ⟨t, ht, ha⟩ b ⟨u, hu, hb⟩ h
      rcases comparable.total ht hu with htu | hut
      · exact (hchain hu).2 a (htu ha) b hb h
      · exact (hchain ht).2 a ha b (hut hb) h)
  let f : SC X X := ⟨fun x => if x ∈ cone s then d else w, by
    intro t hn ht x hx
    by_cases h : x ∈ cone s
    · constructor
      · rintro _ ⟨z, hz, rfl⟩
        simp [h, below (hx.1 hz) h]
      · intro b hb
        obtain ⟨z, hz⟩ := hn
        simpa only [h, below (hx.1 hz) h, ite_true] using hb (mem_image_of_mem _ hz)
    · constructor
      · rintro _ ⟨z, hz, rfl⟩
        simp only [h, ite_false]
        split <;> first | exact hd | exact le_rfl
      · intro b hb
        obtain ⟨z, hz, hzs⟩ := exitCone hs.2 hn ht hx h
        simpa only [h, hzs, ite_false] using hb (mem_image_of_mem _ hz)⟩
  let y := R.lam f
  have hy : ∀ z : X, z ≤ y → z ∉ cone s := by
    rintro z hzy ⟨a, ha, hza⟩
    have hm : a ∈ cone s := ⟨a, ha, le_rfl⟩
    have he : R.app y a = d := (R.beta f a).trans (ite_eq_left hm)
    exact bad ⟨R.app z a, (R.mono hza le_rfl).trans (hs.1 a ha).le,
      (R.mono hzy le_rfl).trans he.le⟩
  let g : SC X X := ⟨tint s c d w y, tint_cont s c d w y hc hd hs.2 hy⟩
  let z := R.lam g
  have hzy : z ≤ y := R.lam_mono (show g ≤ f from by
    intro a
    change tint s c d w y a ≤ if a ∈ cone s then d else w
    unfold tint
    split
    · exact le_rfl
    split <;> first | exact hc | exact le_rfl)
  have hzz : R.app z z = c := (R.beta g z).trans (by
    change tint s c d w y z = c
    simp [tint, hy z hzy, hzy])
  have disj (a : X) (ha : a ∈ s) : ¬ Common z a := by
    rintro ⟨v, hvz, hva⟩
    exact hy v (hvz.trans hzy) ⟨a, ha, hva⟩
  have hnew : insert z s ∈ good := by
    constructor
    · rintro a (rfl | ha)
      · exact hzz
      · exact hs.1 _ ha
    · rintro a (rfl | ha) b (rfl | hb) h
      · rfl
      · exact (disj _ hb h).elim
      · exact (disj _ ha h.symm).elim
      · exact hs.2 _ ha _ hb h
  exact hy z hzy ⟨z, maximal hnew (subset_insert _ _) (mem_insert _ _), le_rfl⟩

end ReprOrder
end Scott

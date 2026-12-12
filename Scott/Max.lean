module

public import Scott.MaxIdeal
public import Scott.Lower
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-! A least incompatible pair of compact core elements forces a contradiction. -/

namespace Scott.Core

open Set

universe u

variable {D : Type u} [CompletePartialOrder D] {M : Model D} (C : Core M)

private lemma pair_bound {x y z : D} (hx : x ≤ z) (hy : y ≤ z) :
    z ∈ upperBounds ({x, y} : Set D) := by
  rintro _ (rfl | h)
  · exact hx
  · exact (mem_singleton_iff.mp h).symm ▸ hy

private lemma compact_pair_lub {x y z : D} (kx : IsCompactElement x) (ky : IsCompactElement y)
    (h : IsLUB ({x, y} : Set D) z) : IsCompactElement z := by
  intro s u hn hd hu hz
  obtain ⟨a, ha, hxa⟩ := kx s u hn hd hu ((h.1 (mem_insert _ _)).trans hz)
  obtain ⟨b, hb, hyb⟩ := ky s u hn hd hu
    ((h.1 (mem_insert_of_mem _ (mem_singleton _))).trans hz)
  obtain ⟨c, hc, hac, hbc⟩ := hd _ ha _ hb
  exact ⟨c, hc, h.2 (pair_bound (hxa.trans hac) (hyb.trans hbc))⟩

private lemma common_compact {x y : D} (hx : x ∈ C.A) (hy : y ∈ C.A)
    (kx : IsCompactElement x) (ky : IsCompactElement y) :
    ∃ z ∈ C.A, x ≤ z ∧ y ≤ z := by
  by_contra hn
  let p : C.A := ⟨x, hx⟩
  let q : C.A := ⟨y, hy⟩
  have : Finite (C.Principal p) := Principal.finite C p kx
  have : Finite (C.Principal q) := Principal.finite C q ky
  let bad : Set (C.Principal p × C.Principal q) :=
    {t | ¬ ∃ z ∈ C.A, t.1.val ≤ z ∧ t.2.val ≤ z}
  have hne : bad.Nonempty := ⟨(⟨x, hx, le_rfl⟩, ⟨y, hy, le_rfl⟩), hn⟩
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := (Set.toFinite bad).exists_minimal hne
  apply hab
  apply C.bounds_pair a.property.1 b.property.1
    (C.compact_below hx kx a.property.1 a.property.2)
    (C.compact_below hy ky b.property.1 b.property.2)
  intro t ht
  obtain ⟨ha', hle, hat⟩ := (C.row a.property.1 t).1
  obtain ⟨hb', hle', hbt⟩ := (C.row b.property.1 t).1
  let a' : C.Principal p := ⟨_, ha', hle.trans a.property.2⟩
  let b' : C.Principal q := ⟨_, hb', hle'.trans b.property.2⟩
  have hgood : ∃ z ∈ C.A, a'.val ≤ z ∧ b'.val ≤ z := by
    by_contra h'
    have h := hmin (show (a', b') ∈ bad from h') ⟨hle, hle'⟩
    exact ht ⟨le_trans h.1 hat, le_trans h.2 hbt⟩
  obtain ⟨z, hz, haz, hbz⟩ := hgood
  exact C.bounded_lub (pair_subset ha' hb') hz (pair_bound haz hbz)

/-- The core is directed on its ambient compact elements, hence has a greatest point. -/
theorem hasGreatest : ∃ a ∈ C.A, ∀ x ∈ C.A, x ≤ a := by
  let K := {a ∈ C.A | IsCompactElement a}
  have hne : K.Nonempty := by
    obtain ⟨a, ha⟩ := C.ne
    have h := (C.row ha ⊥).1
    exact ⟨_, h.1, (le_bot_iff.mp h.2.2).symm ▸ IsCompactElement.bot⟩
  have hd : DirectedOn (· ≤ ·) K := by
    intro x hx y hy
    obtain ⟨b, hb, hxb, hyb⟩ := C.common_compact hx.1 hy.1 hx.2 hy.2
    obtain ⟨z, hz, h⟩ := C.bounded_lub (pair_subset hx.1 hy.1) hb (pair_bound hxb hyb)
    exact ⟨z, ⟨hz, compact_pair_lub hx.2 hy.2 h⟩, h.1 (mem_insert _ _),
      h.1 (mem_insert_of_mem _ (mem_singleton _))⟩
  exact ⟨sSup K, C.dirClosed hne hd hd.isLUB_sSup (fun _ h => h.1),
    fun _ hx => C.compact_test hx fun _ ha ka _ => hd.le_sSup ⟨ha, ka⟩⟩

end Scott.Core

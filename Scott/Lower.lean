module

public import Scott.Bottom

@[expose] public section

/-! Restrict the model to the cone above a minimal incompatible pair. -/

namespace Scott
open Set
open scoped Classical
universe u

variable {D : Type u} [CompletePartialOrder D] {M : Model D}

namespace Core
private theorem pair_lub {p q : D} (kp : IsCompactElement p)
    (kq : IsCompactElement q) {x : D} {s : Set D} (hn : s.Nonempty)
    (hd : DirectedOn (· ≤ ·) s) (hx : IsLUB s x) (h : p ≤ x ∧ q ≤ x) :
    ∃ y ∈ s, p ≤ y ∧ q ≤ y := by
  obtain ⟨a, ha, hpa⟩ := kp s x hn hd hx h.1
  obtain ⟨b, hb, hqb⟩ := kq s x hn hd hx h.2
  obtain ⟨y, hy, hay, hby⟩ := hd _ ha _ hb
  exact ⟨y, hy, hpa.trans hay, hqb.trans hby⟩

private def U (p q : D) := {x : D | p ≤ x ∧ q ≤ x}
private theorem upU {p q x y : D} (hx : x ∈ U p q) (h : x ≤ y) : y ∈ U p q :=
  ⟨hx.1.trans h, hx.2.trans h⟩

variable (C : Core M) {p q : D}
variable (hp : p ∈ C.A) (hq : q ∈ C.A)
variable (kp : IsCompactElement p) (kq : IsCompactElement q)
variable (bd : ∀ x : D, ¬ (p ≤ x ∧ q ≤ x) → ∃ a ∈ C.A, IsLUB ({M.app p x, M.app q x} : Set D) a)

private noncomputable def fill (f : SC (U p q) (U p q)) (x : D) :=
  if h : x ∈ U p q then (f.val ⟨x, h⟩).val else (bd x h).choose

private theorem fill_row (f : SC (U p q) (U p q)) (x : D)
    (h : x ∉ U p q) : IsLUB ({M.app p x, M.app q x} : Set D) (fill C bd f x) := by
  rw [fill, dite_eq_right h]
  exact (bd x h).choose_spec.2

private theorem fill_in (f : SC (U p q) (U p q)) (x : D)
    (h : x ∈ U p q) : fill C bd f x = (f.val ⟨x,h⟩).val := dite_eq_left h

include hp hq in
private theorem le_fill (f : SC (U p q) (U p q)) (x : D) :
    M.app p x ≤ fill C bd f x ∧ M.app q x ≤ fill C bd f x := by
  by_cases hx : x ∈ U p q
  · rw [C.fill_in bd f x hx]
    have h := (f.val ⟨x,hx⟩).property
    exact ⟨(C.row hp x).1.2.1.trans h.1, (C.row hq x).1.2.1.trans h.2⟩
  · have h := (C.fill_row bd f x hx).1
    exact ⟨h (mem_insert _ _), h (mem_insert_of_mem _ rfl)⟩

include hp hq kp kq in
private theorem fill_sc (f : SC (U p q) (U p q)) : ScottContinuous (fill C bd f) := by
  have hm : Monotone (fill C bd f) := by
    intro x y h
    by_cases hx : x ∈ U p q
    · rw [C.fill_in bd f x hx, C.fill_in bd f y (upU hx h)]
      exact f.property.monotone (a := ⟨x,hx⟩) (b := ⟨y,upU hx h⟩) h
    apply (C.fill_row bd f x hx).2
    rintro a (rfl|rfl)
    · exact (M.app_mono le_rfl h).trans (C.le_fill hp hq bd f _).1
    · exact (M.app_mono le_rfl h).trans (C.le_fill hp hq bd f _).2
  intro s hn hd x hx
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact hm (hx.1 ha)
  intro b hb
  by_cases hu : x ∈ U p q
  · obtain ⟨z, hz, hzu⟩ := pair_lub kp kq hn hd hx hu
    have hbu : b ∈ U p q := by
      have h := hb (mem_image_of_mem (fill C bd f) hz)
      rw [C.fill_in bd f z hzu] at h
      exact upU (f.val ⟨z,hzu⟩).property h
    let t : Set (U p q) := {a | a.val ∈ s}
    have tn : t.Nonempty := ⟨⟨z,hzu⟩,hz⟩
    have td : DirectedOn (· ≤ ·) t := by
      intro i hi j hj
      obtain ⟨w, hw, hiw, hjw⟩ := hd i.val hi j.val hj
      exact ⟨⟨w,upU i.property hiw⟩, hw, hiw, hjw⟩
    have tx : IsLUB t ⟨x,hu⟩ := by
      refine ⟨fun i hi => hx.1 (show i.val ∈ s from hi), ?_⟩
      intro a ha
      refine hx.2 (show a.val ∈ upperBounds s from ?_)
      intro v hv
      obtain ⟨w, hw, hvw, hzw⟩ := hd v hv z hz
      exact hvw.trans (ha (show (⟨w, upU hzu hzw⟩ : U p q) ∈ t from hw))
    rw [C.fill_in bd f _ hu]
    refine (f.property tn td tx).2 (show (⟨b,hbu⟩ : U p q) ∈ upperBounds (f.val '' t) from ?_)
    rintro _ ⟨i, hi, rfl⟩
    have h := hb (mem_image_of_mem (fill C bd f) (show i.val ∈ s from hi))
    rw [C.fill_in bd f _ i.property] at h
    exact h
  · apply (C.fill_row bd f _ hu).2
    rintro a (rfl|rfl)
    · apply (M.sc_right p hn hd hx).2
      rintro _ ⟨z, hz, rfl⟩
      exact (C.le_fill hp hq bd f z).1.trans (hb (mem_image_of_mem _ hz))
    · apply (M.sc_right q hn hd hx).2
      rintro _ ⟨z, hz, rfl⟩
      exact (C.le_fill hp hq bd f z).2.trans (hb (mem_image_of_mem _ hz))

include hp hq kp kq in
theorem bounds_pair (hgood : ∀ x : D, ¬ (p ≤ x ∧ q ≤ x) →
    ∃ a ∈ C.A, IsLUB ({M.app p x, M.app q x} : Set D) a) :
    ∃ c ∈ C.A, p ≤ c ∧ q ≤ c := by
  let extU := fun f : SC (U p q) (U p q) =>
    (⟨C.fill hgood f, C.fill_sc hp hq kp kq hgood f⟩ : SC D D)
  have ge (f : SC (U p q) (U p q)) : M.G (extU f) ∈ U p q := by
    exact ⟨(C.eta hp).trans (M.contG.monotone (show M.F p ≤ extU f from
      fun z => (C.le_fill hp hq hgood f z).1)),
      (C.eta hq).trans (M.contG.monotone (show M.F q ≤ extU f from
      fun z => (C.le_fill hp hq hgood f z).2))⟩
  have act (x y : U p q) : M.app x.val y.val ∈ U p q :=
    ⟨(C.idem hp).ge.trans (M.app_mono x.property.1 y.property.1),
     (C.idem hq).ge.trans (M.app_mono x.property.2 y.property.2)⟩
  let R : ReprOrder (U p q) := {
    app := fun x y => ⟨_, act x y⟩
    mono := fun h k => M.app_mono h k
    lam := fun f => ⟨_, ge f⟩
    lam_mono := by
      intro f g h
      apply M.contG.monotone (a := extU f) (b := extU g)
      intro x
      change C.fill hgood f x ≤ C.fill hgood g x
      by_cases he : x ∈ U p q
      · rw [C.fill_in hgood f x he, C.fill_in hgood g x he]
        exact h ⟨x,he⟩
      · simp only [fill, dite_eq_right he, le_refl]
    beta := by
      intro f x
      apply Subtype.ext
      change M.app (M.G (extU f)) x.val = (f.val x).val
      rw [M.beta]
      exact C.fill_in hgood f x.val x.property
    fixed := by
      intro f
      obtain ⟨x, hx, hall⟩ := C.fixed (extU f)
      have hx' : x ∈ U p q :=
        ⟨hall _ hp (fun z => (C.le_fill hp hq hgood f z).1),
         hall _ hq (fun z => (C.le_fill hp hq hgood f z).2)⟩
      exact ⟨⟨x,hx'⟩, Subtype.ext ((C.fill_in hgood f x hx').symm.trans hx)⟩ }
  obtain ⟨z, hz⟩ := R.hasBottom
  obtain ⟨c, hc, hzc⟩ := C.meetAll (z := z.val)
    (fun b hb => hz ⟨b,hb p hp,hb q hq⟩)
  exact ⟨c, hc, hzc p hp z.property.1, hzc q hq z.property.2⟩

end Core
end Scott

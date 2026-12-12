module

public import Scott.MaxBounds
public import Scott.Points

@[expose] public section

/-! The principal ideal of a common idempotent, with its continuous meet adjoint. -/

namespace Scott.Core

open Set

universe u

variable {D : Type u} [CompletePartialOrder D] {M : Model D} (C : Core M)

abbrev Principal (p : C.A) := {a : D // a ∈ C.A ∧ a ≤ p.val}

variable (p : C.A)

namespace Principal

theorem lub (s : Set (C.Principal p)) :
    ∃ x : C.Principal p, IsLUB (Subtype.val '' s) x.val := by
  have hu : p.val ∈ upperBounds (Subtype.val '' s) := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property.2
  obtain ⟨x, hx, hl⟩ := C.bounded_lub (S := Subtype.val '' s)
    (by rintro _ ⟨a, _, rfl⟩; exact a.property.1) p.property hu
  exact ⟨⟨x, hx, hl.2 hu⟩, hl⟩

noncomputable instance : CompleteLattice (C.Principal p) :=
  letI : SupSet (C.Principal p) := ⟨fun s => (lub C p s).choose⟩
  completeLatticeOfSup _ fun s =>
    IsLUB.of_image (f := Subtype.val) (fun {_ _} => Iff.rfl) (lub C p s).choose_spec

@[simp]
theorem val_top : (⊤ : C.Principal p).val = p.val :=
  le_antisymm (⊤ : C.Principal p).property.2
    (show (⟨p.val, p.property, le_rfl⟩ : C.Principal p) ≤ ⊤ from le_top)

theorem embed_sc : ScottContinuous (Subtype.val : C.Principal p → D) := by
  intro s _ _ x hx
  obtain ⟨u, hu⟩ := lub C p s
  rw [hx.unique (IsLUB.of_image (f := Subtype.val) (fun {_ _} => Iff.rfl) hu)]
  exact hu

def proj (x : D) : C.Principal p :=
  ⟨M.app p.val x, (C.row p.property x).1.1, (C.row p.property x).1.2.1⟩

@[simp] theorem proj_embed (x : C.Principal p) : proj C p x.val = x :=
  Subtype.ext <| le_antisymm (C.row p.property x.val).1.2.2
    ((C.row p.property x.val).2 ⟨x.property.1, x.property.2, le_rfl⟩)

theorem proj_sc : ScottContinuous (proj C p) := by
  intro s hn hd x hx
  apply IsLUB.of_image (f := Subtype.val) (fun {_ _} => Iff.rfl)
  rw [Set.image_image]
  exact M.sc_right p.val hn hd hx

theorem le_proj (a : C.Principal p) (x : D) : a ≤ proj C p x ↔ a.val ≤ x :=
  ⟨fun h => le_trans (show a.val ≤ (proj C p x).val from h) (C.row p.property x).1.2.2,
   fun h => (C.row p.property x).2 ⟨a.property.1, a.property.2, h⟩⟩

theorem app_proj (a : C.Principal p) (x : D) :
    M.app a.val x = (a ⊓ proj C p x).val := by
  apply le_antisymm
  · have ha := (C.row a.property.1 x).1
    let t : C.Principal p := ⟨_, ha.1, ha.2.1.trans a.property.2⟩
    exact show t ≤ a ⊓ proj C p x from le_inf ha.2.1 ((le_proj C p t x).2 ha.2.2)
  · exact (C.row a.property.1 x).2
      ⟨(a ⊓ proj C p x).property.1, (show a ⊓ proj C p x ≤ a from inf_le_left), (le_proj C p _ _).1 inf_le_right⟩

theorem inf_sc (u : C.Principal p) : ScottContinuous (fun t : C.Principal p => t ⊓ u) := by
  intro s hn hd x hx
  apply IsLUB.of_image (f := Subtype.val) (fun {_ _} => Iff.rfl)
  rw [Set.image_image]
  have h (t : C.Principal p) : M.app t.val u.val = (t ⊓ u).val := by
    rw [app_proj C p t, proj_embed]
  simp_rw [← h]
  exact (embed_sc C p).comp (M.sc_left u.val) hn hd hx

def liftMap (f : SC (C.Principal p) (C.Principal p)) : SC D D :=
  ⟨fun x => (f.val (proj C p x)).val,
   ((proj_sc C p).comp f.property).comp (embed_sc C p)⟩

theorem lift_sc : ScottContinuous (liftMap C p) := by
  apply SC.of_eval
  intro x
  exact (SC.eval (proj C p x)).comp (embed_sc C p)

def gamma (f : SC (C.Principal p) (C.Principal p)) : C.Principal p :=
  proj C p (M.G (liftMap C p f))

theorem gamma_sc : ScottContinuous (gamma C p) :=
  ((lift_sc C p).comp M.contG).comp (proj_sc C p)

theorem gamma_iff (f : SC (C.Principal p) (C.Principal p)) (a : C.Principal p) :
    a ≤ gamma C p f ↔ ∀ z, a ⊓ z ≤ f.val z := by
  rw [gamma, le_proj]
  constructor
  · intro ha z
    have h := M.app_mono ha (le_refl z.val)
    rw [M.beta, app_proj C p a, proj_embed] at h
    change (a ⊓ z).val ≤ (f.val (proj C p z.val)).val at h
    rwa [proj_embed] at h
  · intro h
    apply (C.eta a.property.1).trans
    apply M.contG.monotone
    intro x
    change M.app a.val x ≤ (f.val (proj C p x)).val
    rw [app_proj C p a]
    exact h _

theorem compact_val (k : C.Principal p) :
    IsCompactElement k.val ↔ IsCompactElement k := by
  constructor
  · intro hk s u hn hd hu hku
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := hk _ _
      (hn.image Subtype.val) (hd.mono_comp (embed_sc C p).monotone)
      (embed_sc C p hn hd hu) hku
    exact ⟨x, hx, h⟩
  · intro hk s u hn hd hu hku
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := hk _ _
      (hn.image (proj C p)) (hd.mono_comp (proj_sc C p).monotone)
      (proj_sc C p hn hd hu) ((le_proj C p k u).2 hku)
    exact ⟨x, hx, (le_proj C p k x).1 h⟩

theorem finite (hp : IsCompactElement p.val) : Finite (C.Principal p) := by
  apply finite_of_top_compact (gamma C p) (gamma_sc C p) (gamma_iff C p) (inf_sc C p)
  apply (compact_val C p ⊤).1
  rwa [val_top]

end Principal

open Principal

/-- Compact elements of the core below a given ambient point detect comparison. -/
theorem compact_test {x y : D} (hx : x ∈ C.A)
    (h : ∀ a ∈ C.A, IsCompactElement a → a ≤ x → a ≤ y) : x ≤ y := by
  let p : C.A := ⟨x, hx⟩
  have : IsCompactlyGenerated (C.Principal p) :=
    compactly_generated (gamma C p) (gamma_sc C p) (gamma_iff C p) (inf_sc C p)
  have ht : (⊤ : C.Principal p) ≤ proj C p y := by
    refine le_iff_forall_isCompactElement.mpr fun a ha _ =>
      (le_proj C p a y).2 (h _ a.property.1 ((compact_val C p a).2 ha) a.property.2)
  have hv := (le_proj C p ⊤ y).1 ht
  rwa [val_top] at hv

theorem compact_below {x y : D} (hx : x ∈ C.A) (kx : IsCompactElement x)
    (hy : y ∈ C.A) (hyx : y ≤ x) : IsCompactElement y := by
  let p : C.A := ⟨x, hx⟩
  have : Finite (C.Principal p) := Principal.finite C p kx
  let a : C.Principal p := ⟨y, hy, hyx⟩
  exact (compact_val C p a).2 (IsCompactElement.of_wellFoundedGT a)

end Scott.Core

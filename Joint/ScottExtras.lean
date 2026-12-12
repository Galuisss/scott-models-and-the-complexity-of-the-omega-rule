import Scott

/-! The weak-head behaviour of the witness, compactness in the core with
its own order, and the least element obtained from a choice of representatives. -/

namespace Scott

open Set

universe u

theorem Witness.noHeadLam_U : NoHeadLam Witness.U :=
  Witness.noHeadLam_head.left Witness.K

namespace Core

variable {D : Type u} [CompletePartialOrder D] {M : Model D} (C : Core M)

/-- Directed joins in the core exist and agree with the ambient joins. -/
theorem directed_lub (s : Set C.A) (hn : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) :
    ∃ u : C.A, IsLUB s u ∧ IsLUB (Subtype.val '' s) u.val := by
  have h : DirectedOn (· ≤ ·) (Subtype.val '' s) := hd.mono_comp (fun _ _ h => h)
  have hu := h.isLUB_sSup
  have ha := C.dirClosed (hn.image _) h hu (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  exact ⟨⟨_, ha⟩, IsLUB.of_image (f := Subtype.val) (fun {_ _} => Iff.rfl) hu, hu⟩

/-- To test compactness of k in D, project each point x to k x in the core. -/
theorem compact_val (k : C.A) : IsCompactElement k.val ↔ IsCompactElement k := by
  constructor
  · intro hk s u hn hd hu hku
    obtain ⟨v, hv, he⟩ := C.directed_lub s hn hd
    rw [hu.unique hv] at hku
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ :=
      hk _ _ (hn.image _) (hd.mono_comp (fun _ _ h => h)) he hku
    exact ⟨x, hx, h⟩
  · intro hk s u hn hd hu hku
    let r (x : D) : C.A := ⟨_, (C.row k.property x).1.1⟩
    have hr : ScottContinuous r := by
      intro t nt dt y hy
      apply IsLUB.of_image (f := Subtype.val) (fun {_ _} => Iff.rfl)
      rw [image_image]
      exact M.sc_right k.val nt dt hy
    have le : k ≤ r u := (C.row k.property u).2 ⟨k.property, le_rfl, hku⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ :=
      hk _ _ (hn.image r) (hd.mono_comp hr.monotone) (hr hn hd hu) le
    exact ⟨x, hx, le_trans (show k.val ≤ (r x).val from h) (C.row k.property x).1.2.2⟩

theorem compactly_generated : IsCompactlyGenerated C.A := by
  constructor
  intro a
  refine ⟨{k ≤ a | IsCompactElement k}, fun _ h => h.2, fun _ h => h.1, ?_⟩
  intro b hb
  exact C.compact_test a.property fun x hx hc h =>
    hb (a := ⟨x, hx⟩) ⟨h, (C.compact_val _).mp hc⟩

/-- The compact elements below a form a nonempty directed set with join a. -/
theorem algebraic (a : C.A) :
    let K := {k ≤ a | IsCompactElement k}
    K.Nonempty ∧ DirectedOn (· ≤ ·) K ∧ IsLUB K a := by
  have := C.compactly_generated
  have lift (p : C.Principal a) :
      IsCompactElement p ↔ IsCompactElement (⟨p.val, p.property.1⟩ : C.A) :=
    (Principal.compact_val C a p).symm.trans (C.compact_val ⟨p.val, p.property.1⟩)
  refine ⟨?_, ?_, isLUB_setOfPred_le_and_isCompactElement a⟩
  · let p := (⊥ : C.Principal a)
    exact ⟨⟨_, p.property.1⟩, p.property.2, (lift p).mp IsCompactElement.bot⟩
  · intro x hx y hy
    let p : C.Principal a := ⟨x, x.property, hx.1⟩
    let q : C.Principal a := ⟨y, y.property, hy.1⟩
    have hc := ((lift p).mpr hx.2).sup ((lift q).mpr hy.2)
    exact ⟨⟨_, (p ⊔ q).property.1⟩, ⟨(p ⊔ q).property.2, (lift _).mp hc⟩,
      show p ≤ p ⊔ q from le_sup_left, show q ≤ p ⊔ q from le_sup_right⟩

theorem finite_principal (k : C.A) (hk : IsCompactElement k) : Finite (Iic k) := by
  have := Principal.finite C k ((C.compact_val k).mpr hk)
  apply Finite.of_injective (fun x : Iic k => (⟨x.val, x.val.property, x.property⟩ : C.Principal k))
  exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : C.Principal k → D) h))

end Core

/-- Continuous application and a monotone choice of representatives suffice
for a least element. Self-application supplies the fixed points. -/
theorem ReprOrder.hasBottom_of_continuous {X : Type u} [PartialOrder X]
    (app : X → X → X) (cont : ScottContinuous (fun xy : X × X => app xy.1 xy.2))
    (lam : SC X X → X) (mono : Monotone lam)
    (beta : ∀ (f : SC X X) x, app (lam f) x = f.val x) : ∃ b : X, ∀ x, b ≤ x := by
  refine ReprOrder.hasBottom ⟨app, ?_, lam, mono, beta, ?_⟩
  · exact fun {a b c d} h k => cont.monotone (show (a,c) ≤ (b,d) from ⟨h,k⟩)
  · intro f
    let g : SC X X := ⟨fun x => f.val (app x x),
      ((ScottContinuous.id.prodMk ScottContinuous.id).comp cont).comp f.property⟩
    exact ⟨app (lam g) (lam g), (beta g (lam g)).symm⟩

end Scott

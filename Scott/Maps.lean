module

public import Scott.Base

@[expose] public section

/-! Directed suprema of continuous maps are pointwise. -/

namespace Scott
open Set

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

section FunctionSpace
variable [PartialOrder X] [PartialOrder Y]

theorem SC.isLUB_of_pointwise {s : Set (SC X Y)} {f : SC X Y}
    (h : ∀ x, IsLUB ((fun g : SC X Y => g.val x) '' s) (f.val x)) : IsLUB s f :=
  ⟨fun _ hg x => (h x).1 (mem_image_of_mem _ hg),
   fun _ hb x => (h x).2 (by rintro _ ⟨g, hg, rfl⟩; exact hb hg x)⟩

theorem SC.of_eval [PartialOrder Z] {f : X → SC Y Z}
    (h : ∀ y, ScottContinuous (fun x => (f x).val y)) : ScottContinuous f := by
  intro s hn hd x hx
  apply SC.isLUB_of_pointwise
  intro y
  rw [Set.image_image]
  exact h y hn hd hx

end FunctionSpace

theorem SC.eval [PartialOrder X] [CompletePartialOrder Y] (x : X) :
    ScottContinuous (fun g : SC X Y => g.val x) := by
  intro s hn hd g hg
  let ev := fun (a : X) (f : SC X Y) => f.val a
  let k := fun a => sSup (ev a '' s)
  have hk (a : X) : IsLUB (ev a '' s) (k a) :=
    (hd.mono_comp (g := ev a) (fun _ _ h => h a)).isLUB_sSup
  have hc : ScottContinuous k := by
    intro d dn dd z hz
    constructor
    · rintro _ ⟨a, ha, rfl⟩
      exact (hk a).2 (by
        rintro _ ⟨f, hf, rfl⟩
        exact (f.property.monotone (hz.1 ha)).trans ((hk z).1 (mem_image_of_mem _ hf)))
    · intro b hb
      apply (hk z).2
      rintro _ ⟨f, hf, rfl⟩
      exact (f.property dn dd hz).2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact ((hk a).1 (mem_image_of_mem _ hf)).trans (hb (mem_image_of_mem _ ha)))
  have eq := hg.unique (SC.isLUB_of_pointwise (f := ⟨k, hc⟩) hk)
  rw [eq]
  exact hk x

variable {D : Type u} [CompletePartialOrder D] (M : Model D)

theorem Model.sc_app : ScottContinuous (fun t : D × D => M.app t.1 t.2) :=
  ScottContinuous.fromProd (fun a => (M.F a).property)
    (fun b => M.contF.comp (SC.eval b))

theorem Model.app_cont [Preorder Y] {f g : Y → D} (hf : ScottContinuous f)
    (hg : ScottContinuous g) : ScottContinuous (fun y => M.app (f y) (g y)) :=
  (hf.prodMk hg).comp M.sc_app

theorem Model.sc_left (y : D) : ScottContinuous (fun x => M.app x y) :=
  M.contF.comp (SC.eval y)

theorem Model.sc_right (x : D) : ScottContinuous (M.app x) := (M.F x).property

variable {M} (C : Core M)

theorem Core.idem {a : D} (ha : a ∈ C.A) : M.app a a = a :=
  le_antisymm (C.row ha a).1.2.1 ((C.row ha a).2 ⟨ha, le_rfl, le_rfl⟩)

theorem Core.fixed (f : SC D D) :
    ∃ x : D, f.val x = x ∧ ∀ a ∈ C.A, M.F a ≤ f → a ≤ x := by
  let d : SC D D := ⟨fun x => f.val (M.app x x),
    (M.app_cont ScottContinuous.id ScottContinuous.id).comp f.property⟩
  have he (a : D) (ha : a ∈ C.A) (hf : M.F a ≤ f) : a ≤ M.G d := by
    apply (C.eta ha).trans
    apply M.contG.monotone
    intro x
    obtain ⟨hb, hba, hbx⟩ := (C.row ha x).1
    have h := (C.idem hb).ge.trans (M.app_mono hbx hbx)
    exact ((C.row ha (M.app x x)).2 ⟨hb, hba, h⟩).trans (hf _)
  refine ⟨M.app (M.G d) (M.G d), ?_, fun a ha hf =>
    (C.idem ha).ge.trans (M.app_mono (he a ha hf) (he a ha hf))⟩
  exact (M.beta d (M.G d)).symm

theorem Core.fix (P : Set D) (hp : P ⊆ C.A) (f : SC D D) (hf : ∀ a ∈ P, M.F a ≤ f) :
    ∃ x ∈ upperBounds P, f.val x = x := by
  obtain ⟨x, hx, hu⟩ := C.fixed f
  exact ⟨x, fun a ha => hu a (hp ha) (hf a ha), hx⟩

end Scott

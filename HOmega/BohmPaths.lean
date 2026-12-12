import HOmega.BohmBeta
import HOmega.MachineProbeSpine

namespace HOmega.Bohm
open T Run Probe

/-- The number of binders, de Bruijn index of the head and number of children. -/
abbrev Label := Nat × Nat × Nat

def node (k i : Nat) (l : List T) := lams k (spine (.var i) l)

/-- A finite Böhm-tree observation. An address with no observation denotes ⊥
    if its parent has the corresponding child. -/
inductive Read : T → List Nat → Label → Prop where
  | root {p : T} {k i : Nat} {l : List T} :
      BetaRed p (node k i l) → Read p [] (k,i,l.length)
  | child {p u : T} {k i j : Nat} {l : List T} {d : List Nat} {z : Label} :
      BetaRed p (node k i l) → l[j]? = some u → Read u d z → Read p (j::d) z

def EqBT (x y : T) : Prop := ∀ d z, Read x d z ↔ Read y d z

variable {p q r x y u v : T} {i j k n m : Nat} {l s o : List T}
variable {d : List Nat} {a b : Label}

theorem args_id (l : List T) : Args BetaRed l l := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .refl ih

theorem args_comp (h : Args BetaRed l s) (e : Args BetaRed s o) : Args BetaRed l o := by
  induction h generalizing o with
  | nil => exact e
  | cons f _ ih =>
    cases e with
    | cons g k => exact .cons (f.trans g) (ih k)

theorem args_get {R : T → T → Prop} (h : Args R l s) (e : l[j]? = some u) :
    ∃ v, s[j]? = some v ∧ R u v := by
  induction h generalizing j with
  | nil => simp at e
  | cons f _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      subst u
      exact ⟨_,rfl,f⟩
    | succ j => exact ih e

theorem args_flip {R : T → T → Prop} (h : Args R l s) : Args (fun y x => R x y) s l := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons e ih

theorem beta_spine (e : Beta (spine (.var i) l) x) :
    ∃ s, x = spine (.var i) s ∧ Args BetaRed l s := by
  induction l using snoc_ind generalizing x with
  | nil => cases e
  | snoc l t ih =>
    rw [spine_append,spine,spine] at e
    generalize h : spine (.var i) l = p at e
    cases e with
    | root => exact False.elim ((Head.spine i l).not_lam _ h)
    | left a =>
      rw [← h] at a
      obtain ⟨s,rfl,g⟩ := ih a
      exact ⟨s ++ [t],by rw [spine_append]; rfl, args_snoc g .refl⟩
    | @right _ t' _ a =>
      rw [← h]
      exact ⟨l ++ [t'],by rw [spine_append]; rfl, args_snoc (args_id _) (.single a)⟩

theorem beta_node (e : Beta (node k i l) x) :
    ∃ s, x = node k i s ∧ Args BetaRed l s := by
  induction k generalizing x with
  | zero => exact beta_spine e
  | succ k ih =>
    rw [node,lams] at e
    cases e with
    | lam f =>
      obtain ⟨s,rfl,h⟩ := ih f
      exact ⟨s,rfl,h⟩

theorem red_node (e : BetaRed (node k i l) x) :
    ∃ s, x = node k i s ∧ Args BetaRed l s := by
  generalize h : node k i l = u at e
  induction e generalizing l with
  | refl => exact ⟨l,h.symm,args_id _⟩
  | step a _ ih =>
    rw [← h] at a
    obtain ⟨s,g,b⟩ := beta_node a
    obtain ⟨t,r,c⟩ := ih g.symm
    exact ⟨t,r,args_comp b c⟩

theorem spine_inj (e : spine (.var i) l = spine (.var j) s) : i = j ∧ l = s := by
  induction l using snoc_ind generalizing s with
  | nil =>
    rcases snoc_cases s with rfl | ⟨s,b,rfl⟩
    · exact ⟨T.var.inj e,rfl⟩
    · rw [spine_append] at e; contradiction
  | snoc l a ih =>
    rw [spine_append] at e
    rcases snoc_cases s with rfl | ⟨s,b,rfl⟩
    · contradiction
    · rw [spine_append] at e
      obtain ⟨g,rfl⟩ := T.app.inj e
      obtain ⟨rfl,rfl⟩ := ih g
      exact ⟨rfl,rfl⟩

theorem node_inj (e : node k i l = node n j s) : k = n ∧ i = j ∧ l = s := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl,spine_inj e⟩
    | succ => exact False.elim ((Head.spine i l).not_lam _ e)
  | succ k ih =>
    cases n with
    | zero => exact False.elim ((Head.spine j s).not_lam _ e.symm)
    | succ n =>
      obtain ⟨rfl,h⟩ := ih (n := n) (T.lam.inj e)
      exact ⟨rfl,h⟩

theorem Read.back (h : Read p d a) (e : BetaRed q p) : Read q d a := by
  cases h with
  | root r => exact .root (e.trans r)
  | child r u g => exact .child (e.trans r) u g

theorem Read.move (h : Read p d a) (e : BetaRed p q) : Read q d a := by
  induction h generalizing q with
  | root r =>
    obtain ⟨_,f,g⟩ := r.confluent e
    obtain ⟨s,rfl,h⟩ := red_node f
    rw [args_length h]
    exact .root g
  | child r u _ ih =>
    obtain ⟨_,f,g⟩ := r.confluent e
    obtain ⟨s,rfl,h⟩ := red_node f
    obtain ⟨v,hv,a⟩ := args_get h u
    exact .child g hv (ih a)

theorem read_root (e : BetaRed p (node k i l)) :
    Read p [] a ↔ a = (k,i,l.length) := by
  constructor
  · intro h
    cases h.move e with
    | root r =>
      obtain ⟨s,u,h⟩ := red_node r
      obtain ⟨rfl,rfl,rfl⟩ := node_inj u
      rw [args_length h]
  · rintro rfl
    exact .root e

theorem read_child (e : BetaRed p (node k i l)) :
    Read p (j :: d) a ↔ ∃ u, l[j]? = some u ∧ Read u d a := by
  constructor
  · intro h
    cases h.move e with
    | child r g z =>
      obtain ⟨s,u,h⟩ := red_node r
      obtain ⟨rfl,rfl,rfl⟩ := node_inj u
      obtain ⟨v,hv,b⟩ := args_get (args_flip h) g
      exact ⟨v,hv,z.back b⟩
  · rintro ⟨u,hu,v⟩
    exact .child e hu v

theorem Read.unique (h : Read p d a) (g : Read p d b) : a = b := by
  induction h generalizing b with
  | root e => exact ((read_root e).mp g).symm
  | child r u _ ih =>
    obtain ⟨v,hv,k⟩ := (read_child r).mp g
    cases Option.some.inj (u.symm.trans hv)
    exact ih k

/-- Matching finite observations follows from a productive β head decomposition. -/
theorem eq_of_bisim {R : T → T → Prop}
    (step : ∀ {p q}, R p q → p = q ∨
      ∃ k i l s, BetaRed p (node k i l) ∧ BetaRed q (node k i s) ∧ Args R l s)
    (h : R x y) : EqBT x y := by
  intro d z
  induction d generalizing x y with
  | nil =>
    rcases step h with rfl|⟨k,i,l,s,a,b,e⟩
    · rfl
    · rw [read_root a,read_root b,args_length e]
  | cons j d ih =>
    rcases step h with rfl|⟨k,i,l,s,a,b,e⟩
    · rfl
    · rw [read_child a,read_child b]
      constructor
      · rintro ⟨u,hg,ho⟩
        obtain ⟨v,hv,r⟩ := args_get e hg
        exact ⟨v,hv,(ih r).mp ho⟩
      · rintro ⟨u,hg,ho⟩
        obtain ⟨v,hv,r⟩ := args_get (args_flip e) hg
        exact ⟨v,hv,(ih r).mpr ho⟩

end HOmega.Bohm

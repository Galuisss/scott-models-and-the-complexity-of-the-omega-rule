import HOmega.FixedForward
import HOmega.Projection

namespace HOmega
open T Bohm

variable {p q r x y b u v : T} {l : List T}

theorem Bohm.Dev.par (e : Dev p q) : Par none p q := by
  induction e with
  | var => exact .var
  | atom => exact .atom
  | lam _ ih => exact .lam ih
  | app _ _ ih ik => exact .app ih ik
  | beta _ _ ih ik => exact .beta ih ik

theorem BetaRed.inst (h : BetaRed p q) (k : BetaRed x y) :
    BetaRed (p.inst x) (q.inst y) :=
  (h.lift (S := Beta) (·.inst x) (fun e => ((Dev.single e).inst (.refl x)).red)).trans
    (k.lift (q.inst ·) (fun e => ((Dev.refl q).inst (.single e)).red))

theorem BNF.fixed_beta (h : BNF p) (e : BetaRed p q) : p = q := by
  have nf {p q : T} (e : Beta p q) (h : BNF p) : False := by
    induction e with
    | root => exact h.2.2 _ rfl
    | lam _ ih => exact ih h
    | left _ ih => exact ih h.1
    | right _ ih => exact ih h.2.1
  cases e with
  | refl => rfl
  | step a _ => exact False.elim (nf a h)

namespace Fixed
open Encoding

/-- A parallel step inside a family member can be continued to a full branch. -/
theorem Family.resume (h : Family p) (e : Dev p q) :
    ∃ l t, Family l ∧ Family t ∧ BetaRed q (Bohm.branch l t) := by
  have nums (k : Nat) : Ready (num k) := ⟨num_ground k,num_nf k⟩
  cases h with
  | base n =>
    have f := Focus.self V_ready.2 (root_beta full false).one
    rcases ((f.extend (nums 0)).extend (nums n)).only e.par with rfl | rfl
    · exact (Family.base n).split
    · exact ⟨_,_,.base 0,.base (n+1),
        full_branch false n (V_ready.1.closed.app V_ready.1.closed)
          (a := full) (s := 0) trivial⟩
  | input a s n =>
    have f := Focus.self (U_ready a).2 (root a).one
    rcases ((f.extend (nums s)).extend (nums n)).only e.par with rfl | rfl
    · exact (Family.input a s n).split
    · by_cases hs : a.mem s
      · have g := ((active hs).left (num n)).trans
          (full_branch true n ((U_ready a).1.closed.app (U_ready a).1.closed) hs)
        exact ⟨_,_,.input a _ 0,.input a s (n+1),g⟩
      · exact ⟨_,_,.base 0,.base 1,(inactive_at n hs).trans (ref_branch 0)⟩

theorem Family.not_lam (h : Family p) (b : T) : p ≠ .lam b := by cases h <;> nofun

theorem Family.not_bnf (h : Family p) : ¬BNF p := by
  intro g
  obtain ⟨l,t,_,_,e⟩ := h.split
  exact h.not_lam _ (g.fixed_beta e)

/-- Common syntax with independently chosen family members at designated leaves. -/
inductive Twin : T → T → Prop where
  | leaf {p q : T} : Family p → Family q → Twin p q
  | atom : Twin .atom .atom
  | var {i : Nat} : Twin (.var i) (.var i)
  | lam {p q : T} : Twin p q → Twin (.lam p) (.lam q)
  | app {p q x y : T} : Twin p q → Twin x y → Twin (p ⬝ x) (q ⬝ y)

namespace Twin

theorem refl (p : T) : Twin p p := by
  induction p with
  | atom => exact .atom
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih ik => exact .app ih ik

theorem symm (h : Twin p q) : Twin q p := by
  induction h with
  | leaf a b => exact .leaf b a
  | atom => exact .atom
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih ik => exact .app ih ik

theorem fill (h : Twin p q) (c : T) : Twin (c.fill p) (c.fill q) := by
  induction c with
  | atom => exact h
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih ik => exact .app ih ik

theorem rigid (h : Twin p q) (g : BNF p) : p = q := by
  induction h with
  | leaf a _ => exact (a.not_bnf g).elim
  | atom | var => rfl
  | lam _ ih => exact congrArg T.lam (ih g)
  | app _ _ ih ik => exact congr (congrArg T.app (ih g.1)) (ik g.2.1)

theorem ren (h : Twin p q) (f : Nat → Nat) : Twin (p.ren f) (q.ren f) := by
  induction h generalizing f with
  | leaf a b => rw [a.ground.closed.ren,b.ground.closed.ren]; exact .leaf a b
  | atom => exact .atom
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ik => exact .app (ih _) (ik _)

theorem sub (h : Twin p q) {s t : Nat → T} (g : ∀ i, Twin (s i) (t i)) :
    Twin (p.sub s) (q.sub t) := by
  induction h generalizing s t with
  | leaf a b => rw [a.ground.closed.sub,b.ground.closed.sub]; exact .leaf a b
  | atom => exact .atom
  | var => exact g _
  | lam _ ih =>
    apply Twin.lam
    apply ih (s := up s) (t := up t)
    rintro (_|i)
    · exact .var
    · exact (g i).ren _
  | app _ _ ih ik => exact .app (ih g) (ik g)

theorem inst (h : Twin p q) (g : Twin x y) : Twin (p.inst x) (q.inst y) := by
  apply h.sub (s := ext x T.var) (t := ext y T.var)
  rintro (_|i)
  · exact g
  · exact .var

private theorem leaves (e : Dev p x) (a : Family p) (b : Family q) :
    ∃ u v, BetaRed x u ∧ BetaRed q v ∧ Twin u v := by
  obtain ⟨l,t,hl,ht,r⟩ := a.resume e
  obtain ⟨l',t',hl',ht',s⟩ := b.split
  exact ⟨_,_,r,s,.lam (.lam (.app (.app .var (.leaf hl hl'))
    (.app .var (.app (.leaf ht ht') (.refl _)))))⟩

/-- A parallel step on one side can be matched after finite β reductions
    on both sides. Different successor states are paired independently. -/
theorem simulate (e : Dev p x) (h : Twin p q) :
    ∃ u v, BetaRed x u ∧ BetaRed q v ∧ Twin u v := by
  induction e generalizing q with
  | atom =>
    cases h with
    | atom => exact ⟨_,_,.refl,.refl,.atom⟩
    | leaf a b => exact leaves .atom a b
  | var =>
    cases h with
    | var => exact ⟨_,_,.refl,.refl,.var⟩
    | leaf a b => exact leaves .var a b
  | lam e ih =>
    cases h with
    | leaf a b => exact leaves (.lam e) a b
    | lam a =>
      obtain ⟨_,_,r,s,k⟩ := ih a
      exact ⟨_,_,r.lam,s.lam,.lam k⟩
  | app e f ih ik =>
    cases h with
    | leaf a b => exact leaves (.app e f) a b
    | app a b =>
      obtain ⟨_,_,r,s,k⟩ := ih a
      obtain ⟨_,_,r',s',k'⟩ := ik b
      exact ⟨_,_,r.app r',s.app s',.app k k'⟩
  | beta e f ih ik =>
    cases h with
    | leaf a b => exact leaves (.beta e f) a b
    | app a b =>
      cases a with
      | leaf u _ => exact False.elim (u.not_lam _ rfl)
      | lam a =>
        obtain ⟨_,_,r,s,k⟩ := ih a
        obtain ⟨_,_,r',s',k'⟩ := ik b
        exact ⟨_,_,r.inst r',(s.lam.app s').trans BetaRed.beta,k.inst k'⟩

/-- Project the unused parallel rounds along the extra reductions on the left. -/
private theorem rounds (e : Steps Dev p r) (nf : BNF r)
    (a : BetaRed p x) (h : Twin x y) : BetaRed y r := by
  induction e generalizing x y with
  | refl =>
    cases nf.fixed_beta a
    cases h.rigid nf
    exact .refl
  | step b _ ih =>
    obtain ⟨_,d,k⟩ := Dev.strip a b
    obtain ⟨_,_,u,v,g⟩ := simulate d h
    exact v.trans (ih nf (k.trans u) g)

theorem preserve (h : Twin p q) (nf : BNF r) (e : BetaRed p r) : BetaRed q r := by
  have a : Steps Dev p r := e.bind (fun z => .single (.single z))
  exact rounds a nf .refl h

end Twin
end Fixed
end HOmega

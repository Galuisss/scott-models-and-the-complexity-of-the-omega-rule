import Joint.FlowForward
import HOmega.FixedMorris

/-!
# Normal results in arbitrary contexts

At each distinguished leaf the two terms may use different family members.
A parallel β step can be matched by expanding affected leaves to full branches.
Projecting the remaining parallel rounds over these expansions preserves the
number of rounds still to be simulated.
-/

namespace Joint

open HOmega HOmega.T HOmega.Bohm

variable {p q x y u v r : T}

private theorem consume (f : Focus none p q) (e : BetaRed p r) (ne : p ≠ r) :
    BetaRed q r := by
  induction e with
  | refl => exact (ne rfl).elim
  | step b s ih =>
    rcases f.only b.one.par with rfl | rfl
    · exact ih f ne
    · exact s

/-- Every parallel development of a leaf can finish the original split. -/
theorem Family.resume (h : Family p) (e : Dev p q) :
    ∃ l t, Family l ∧ Family t ∧ BetaRed q (branch l t) := by
  obtain ⟨z,f⟩ := h.focus
  obtain ⟨l,t,a,b,k⟩ := h.split
  refine ⟨l,t,a,b,?_⟩
  rcases f.only e.par with rfl | rfl
  · exact k
  · exact consume f k (f.notLam _)

private theorem Family.not_lam (h : Family p) (b : T) : p ≠ .lam b :=
  h.focus.choose_spec.notLam b

private theorem Family.not_bnf (h : Family p) (n : BNF p) : False := by
  obtain ⟨_,_,_,_,k⟩ := h.split
  exact h.not_lam _ (n.fixed_beta k)

private inductive Aligned : T → T → Prop where
  | leaf {p q : T} : Family p → Family q → Aligned p q
  | atom : Aligned atom atom
  | var {i : Nat} : Aligned (var i) (var i)
  | lam {p q : T} : Aligned p q → Aligned (lam p) (lam q)
  | app {p q x y : T} : Aligned p q → Aligned x y → Aligned (p ⬝ x) (q ⬝ y)

namespace Aligned

private theorem fill (h : Aligned p q) (c : T) : Aligned (c.fill p) (c.fill q) := by
  induction c with
  | atom => exact h
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih ik => exact .app ih ik

private theorem rigid (h : Aligned p q) (n : BNF p) : p = q := by
  induction h with
  | leaf a _ => exact (a.not_bnf n).elim
  | atom | var => rfl
  | lam _ ih => exact congrArg T.lam (ih n)
  | app _ _ ih ik => exact congr (congrArg T.app (ih n.1)) (ik n.2.1)

private theorem ren (h : Aligned p q) (f : Nat → Nat) : Aligned (p.ren f) (q.ren f) := by
  induction h generalizing f with
  | leaf a b => rw [a.ground.closed.ren,b.ground.closed.ren]; exact .leaf a b
  | atom => exact .atom
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ik => exact .app (ih _) (ik _)

private theorem sub (h : Aligned p q) {s t : Nat → T} (g : ∀ i, Aligned (s i) (t i)) :
    Aligned (p.sub s) (q.sub t) := by
  induction h generalizing s t with
  | leaf a b => rw [a.ground.closed.sub,b.ground.closed.sub]; exact .leaf a b
  | atom => exact .atom
  | var => exact g _
  | lam _ ih =>
    apply Aligned.lam
    apply ih (s := up s) (t := up t)
    rintro (_|i)
    · exact .var
    · exact (g i).ren _
  | app _ _ ih ik => exact .app (ih g) (ik g)

private theorem inst (h : Aligned p q) (g : Aligned x y) : Aligned (p.inst x) (q.inst y) := by
  apply h.sub (s := ext x T.var) (t := ext y T.var)
  rintro (_|i)
  · exact g
  · exact .var

private theorem leaves (e : Dev p x) (a : Family p) (b : Family q) :
    ∃ u v, BetaRed x u ∧ BetaRed q v ∧ Aligned u v := by
  obtain ⟨_,_,hl,ht,r⟩ := a.resume e
  obtain ⟨_,_,hl',ht',s⟩ := b.split
  have delta : Aligned Encoding.delta Encoding.delta := .lam (.app .var .var)
  exact ⟨_,_,r,s,.lam (.lam (.app (.app .var (.leaf hl hl'))
    (.app .var (.app (.leaf ht ht') (.app .var (.app delta delta))))))⟩

private theorem simulate (e : Dev p x) (h : Aligned p q) :
    ∃ u v, BetaRed x u ∧ BetaRed q v ∧ Aligned u v := by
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
    | leaf a b => exact (a.not_lam _ rfl).elim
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
      | leaf u _ => exact (u.not_lam _ rfl).elim
      | lam a =>
        obtain ⟨_,_,r,s,k⟩ := ih a
        obtain ⟨_,_,r',s',k'⟩ := ik b
        exact ⟨_,_,r.inst r',(s.lam.app s').trans BetaRed.beta,k.inst k'⟩

private theorem rounds (e : Steps Dev p r) (nf : BNF r)
    (a : BetaRed p x) (h : Aligned x y) : BetaRed y r := by
  induction e generalizing x y with
  | refl =>
    cases nf.fixed_beta a
    cases h.rigid nf
    exact .refl
  | step b _ ih =>
    obtain ⟨_,d,k⟩ := Dev.strip a b
    obtain ⟨_,_,u,v,g⟩ := simulate d h
    exact v.trans (ih nf (k.trans u) g)

private theorem preserve (h : Aligned p q) (nf : BNF r) (e : BetaRed p r) : BetaRed q r :=
  rounds (e.bind (fun z => .single (.single z))) nf .refl h

end Aligned

/-- Normal β-results agree literally, also for open contexts with many holes. -/
theorem Family.beta_context (hp : Family p) (hq : Family q) (c : T) (n : BNF r) :
    BetaRed (c.fill p) r ↔ BetaRed (c.fill q) r :=
  ⟨((Aligned.leaf hp hq).fill c).preserve n,((Aligned.leaf hq hp).fill c).preserve n⟩

theorem Family.normal_context (hp : Family p) (hq : Family q) (c : T) (n : NF r) :
    Red none (c.fill p) r ↔ Red none (c.fill q) r := by
  have one {x y : T} (a : Family x) (b : Family y) (e : Red none (c.fill x) r) :
      Red none (c.fill y) r := by
    obtain ⟨z,h,g⟩ := (beta_nf_iff_normal _).mpr ⟨r,n,e⟩
    exact ((a.beta_context b c g).mp h).red.trans (h.red.to_normal e n)
  exact ⟨one hp hq,one hq hp⟩

end Joint

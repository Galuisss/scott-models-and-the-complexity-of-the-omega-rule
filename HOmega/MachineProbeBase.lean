import HOmega.Head
import HOmega.Diamond
import HOmega.Theory

namespace HOmega.Probe
open T Run

variable {p q r x y b u v : T} {i j k n : Nat} {l s : List T}

def size : T → Nat
  | .atom | .var _ => 1
  | .lam b => size b + 1
  | .app p q => size p + size q + 1

@[simp] theorem size_ren (p : T) (f : Nat → Nat) : size (p.ren f) = size p := by
  induction p generalizing f <;> simp [size, *]

theorem red_ren (h : Red none p q) (f : Nat → Nat) :
    Red none (p.ren f) (q.ren f) :=
  h.lift (·.ren f) (fun e => (e.par.ren valid_none f).red)

theorem red_sub (h : Red none p q) (s : Nat → T) :
    Red none (p.sub s) (q.sub s) :=
  h.lift (·.sub s) (fun e => (e.par.sub valid_none (fun i => .refl (s i))).red)

theorem red_fill (h : Red none p q) (ha : x.Closed) :
    Red none (p.fill x) (q.fill x) := by
  apply h.lift (·.fill x)
  intro a b e
  apply Steps.single
  induction e with
  | delta e => cases e
  | beta => rw [fill_inst _ _ ha]; exact .beta
  | eta => rw [fill_lam, fill_app, fill_ren _ _ ha]; exact .eta
  | lam _ ih => exact .lam ih
  | left e ih => exact .left ih
  | right _ ih => exact .right ih

theorem bnf_ren (h : BNF p) (f : Nat → Nat) : BNF (p.ren f) := by
  induction p generalizing f with
  | var | atom => trivial
  | lam _ ih => exact ih h _
  | app a b ih ik =>
    refine ⟨ih h.1 _, ik h.2.1 _, ?_⟩
    cases a with
    | atom | var | app => intro u; nofun
    | lam c => exact False.elim (h.2.2 _ rfl)

theorem bnf_unren (h : BNF (p.ren Nat.succ)) : BNF p := by
  have e := bnf_ren h Nat.pred
  rw [ren_ren] at e
  change BNF (p.ren id) at e
  rwa [ren_id] at e

theorem bnf_smaller (h : BNF p) (e : One none p q) : BNF q ∧ size q < size p := by
  induction e with
  | delta e => cases e
  | beta => exact False.elim (h.2.2 _ rfl)
  | eta =>
    exact ⟨bnf_unren h.1, by simp [size]; omega⟩
  | lam _ ih =>
    obtain ⟨a,b⟩ := ih h
    exact ⟨a, Nat.succ_lt_succ b⟩
  | left e ih =>
    obtain ⟨a,b⟩ := ih h.1
    refine ⟨⟨a,h.2.1,?_⟩,by simp [size]; omega⟩
    intro z ez
    cases e with
    | delta e => cases e
    | beta => exact h.1.2.2 _ rfl
    | eta | lam => exact h.2.2 _ rfl
    | left | right => contradiction
  | right _ ih =>
    obtain ⟨a,b⟩ := ih h.2.1
    exact ⟨⟨h.1,a,h.2.2⟩, by simp [size]; omega⟩

/-- Terms with a common finite normal form. -/
def Agree (p q : T) := ∃ z, NF z ∧ Red none p z ∧ Red none q z

def Normal (p : T) := ∃ z, NF z ∧ Red none p z

theorem bnf_normal (h : BNF p) : Normal p := by
  induction p using (measure size).wf.induction with
  | h p ih =>
    by_cases hn : NF p
    · exact ⟨_,hn,.refl⟩
    · unfold NF at hn
      obtain ⟨q,hq⟩ := Classical.not_forall.mp hn
      have e := Classical.byContradiction hq
      obtain ⟨b,s⟩ := bnf_smaller h e
      obtain ⟨r,hr,z⟩ := ih q s b
      exact ⟨r,hr,.step e z⟩

theorem Normal.back (h : Normal p) (e : Red none q p) : Normal q := by
  obtain ⟨z,n,r⟩ := h
  exact ⟨z,n,e.trans r⟩

theorem Normal.ren (h : Normal p) (f : Nat → Nat) : Normal (p.ren f) := by
  obtain ⟨z,n,r⟩ := h
  exact (bnf_normal (bnf_ren n.bnf f)).back (red_ren r _)

theorem Agree.symm (h : Agree p q) : Agree q p := by
  obtain ⟨z,n,a,b⟩ := h
  exact ⟨z,n,b,a⟩

theorem Agree.left (h : Agree p q) : Normal p := by
  obtain ⟨z,n,a,_⟩ := h
  exact ⟨z,n,a⟩

theorem Agree.move (h : Agree p q) (a : Red none p x) (b : Red none q y) :
    Agree x y := by
  obtain ⟨z,n,e,f⟩ := h
  exact ⟨z,n,a.to_normal e n,b.to_normal f n⟩

theorem Agree.back (h : Agree p q) (a : Red none x p) (b : Red none y q) :
    Agree x y := by
  obtain ⟨z,n,e,f⟩ := h
  exact ⟨z,n,a.trans e,b.trans f⟩

theorem Agree.of_normal (h : Agree p q) (n : NF q) : Red none p q := by
  obtain ⟨z,_,a,b⟩ := h
  cases b with
  | refl => exact a
  | step e _ => exact False.elim (n _ e)

theorem Agree.ren (h : Agree p q) (f : Nat → Nat) : Agree (p.ren f) (q.ren f) := by
  obtain ⟨z,n,a,b⟩ := h
  obtain ⟨u,g,r⟩ := bnf_normal (bnf_ren n.bnf f)
  exact ⟨u,g,(red_ren a _).trans r,(red_ren b _).trans r⟩

def fresh (p : T) := p.ren Nat.succ ⬝ .var 0

theorem fresh_lam (b : T) : Red none (fresh (.lam b)) b := by
  apply Red.beta.trans
  have e : (fun i => ext (.var 0) T.var (upRen Nat.succ i)) = var := by
    funext i; cases i <;> rfl
  rw [inst, sub_ren, e, sub_id]
  exact .refl

theorem fresh_normal (h : BNF p) : Normal (fresh p) := by
  cases p with
  | lam b => exact (bnf_normal (p := b) h).back (fresh_lam _)
  | atom | var | app =>
    apply bnf_normal
    exact ⟨bnf_ren h _, trivial, by intro; nofun⟩

theorem red_fresh (h : Red none p q) : Red none (fresh p) (fresh q) :=
  (red_ren h Nat.succ).left _

theorem Agree.fresh (h : Agree p q) : Agree (fresh p) (fresh q) := by
  obtain ⟨z,n,a,b⟩ := h
  obtain ⟨u,g,r⟩ := fresh_normal n.bnf
  exact ⟨u,g,(red_fresh a).trans r,(red_fresh b).trans r⟩

theorem fill_fresh (p : T) (h : x.Closed) : (fresh p).fill x = fresh (p.fill x) := by
  rw [fresh, fill_app, fill_ren _ _ h]; rfl

def peel : Nat → T → T
  | 0, p => p
  | k+1, p => peel k (fresh p)

theorem peel_red (e : Red none p q) (k : Nat) : Red none (peel k p) (peel k q) := by
  induction k generalizing p q with
  | zero => exact e
  | succ k ih => exact ih (red_fresh e)

theorem Agree.peel (e : Agree p q) (k : Nat) : Agree (peel k p) (peel k q) := by
  induction k generalizing p q with
  | zero => exact e
  | succ k ih => exact ih e.fresh

theorem peel_lams (k : Nat) (p : T) : Red none (peel k (lams k p)) p := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (peel_red (fresh_lam (lams k p)) k).trans ih

theorem lams_peel (k : Nat) (p : T) : Red none (lams k (peel k p)) p := by
  induction k generalizing p with
  | zero => exact .refl
  | succ k ih => exact (ih (fresh p)).lam.snoc .eta

theorem red_lams (e : Red none p q) (k : Nat) : Red none (lams k p) (lams k q) := by
  induction k with
  | zero => exact e
  | succ k ih => exact ih.lam

theorem fill_lams (k : Nat) (p x : T) : (lams k p).fill x = lams k (p.fill x) := by
  induction k <;> simp [lams, *]

theorem fill_peel (k : Nat) (p : T) (h : x.Closed) : (peel k p).fill x = peel k (p.fill x) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [peel, ih, fill_fresh _ h]; rfl

end HOmega.Probe

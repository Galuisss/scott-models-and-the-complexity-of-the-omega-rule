import HOmega.BohmContext
import HOmega.MachineRigid

namespace HOmega
open T Probe

variable {p q r x y u : T} {l : List T}

def HasBetaNF (p : T) : Prop := ∃ q, BetaRed p q ∧ BNF q

/-- Morris observational equivalence, with every finite context permitted. -/
def Morris (p q : T) := ∀ c : T, HasBetaNF (c.fill p) ↔ HasBetaNF (c.fill q)

private theorem neutral_beta_nf (hp : BNF p) (nl : ∀ b, p ≠ .lam b)
    (a : ∀ x ∈ l, HasBetaNF x) : HasBetaNF (spine p l) := by
  induction l generalizing p with
  | nil => exact ⟨_,.refl,hp⟩
  | cons x l ih =>
    rw [List.forall_mem_cons] at a
    obtain ⟨y,e,n⟩ := a.1
    obtain ⟨z,r,s⟩ := ih (p := p ⬝ y) ⟨hp,n,nl⟩ (by intro; nofun) a.2
    exact ⟨z,((e.right p).spine _).trans r,s⟩

theorem Eval.beta_nf (h : Eval p l) : HasBetaNF (spine p l) := by
  induction h with
  | atom _ ih | var _ ih => exact neutral_beta_nf trivial (by intro; nofun) ih
  | push _ ih => exact ih
  | pop _ ih =>
    obtain ⟨z,r,n⟩ := ih
    exact ⟨z,(BetaRed.beta.spine _).trans r,n⟩
  | lam _ ih =>
    obtain ⟨z,r,n⟩ := ih
    exact ⟨.lam z,r.lam,n⟩

theorem beta_nf_iff_normal (p : T) : HasBetaNF p ↔ Normal p := by
  constructor
  · rintro ⟨z,r,n⟩
    exact (bnf_normal n).back r.red
  · rintro ⟨z,n,r⟩
    exact ((n.bnf.eval [] (by simp) (by simp)).back r).beta_nf

theorem H.morris (h : H p q) : Morris p q := by
  intro c
  rw [beta_nf_iff_normal,beta_nf_iff_normal]
  constructor
  · rintro ⟨r,n,e⟩
    exact ⟨r,n,SameHeadNF.ctx h.headNF.1 h.ground.1 h.ground.2 c n e⟩
  · rintro ⟨r,n,e⟩
    exact ⟨r,n,SameHeadNF.ctx h.headNF.2 h.ground.2 h.ground.1 c n e⟩

namespace Fixed

/-- A context has precisely the same pure β-normal results after any change
    of the tested program, state or counter within this family. -/
theorem Family.beta_context (hp : Family p) (hq : Family q) (c : T) (n : BNF r) :
    BetaRed (c.fill p) r ↔ BetaRed (c.fill q) r :=
  ⟨((Twin.leaf hp hq).fill c).preserve n,((Twin.leaf hq hp).fill c).preserve n⟩

theorem Family.morris (hp : Family p) (hq : Family q) : Morris p q := by
  intro c
  constructor
  · rintro ⟨r,h,n⟩
    exact ⟨r,(hp.beta_context hq c n).mp h,n⟩
  · rintro ⟨r,h,n⟩
    exact ⟨r,(hp.beta_context hq c n).mpr h,n⟩

private theorem Family.normal_one (hp : Family p) (hq : Family q) (c : T) (n : NF r)
    (e : Red none (c.fill p) r) : Red none (c.fill q) r := by
  obtain ⟨z,h,g⟩ := (beta_nf_iff_normal _).mpr ⟨r,n,e⟩
  exact ((hp.beta_context hq c g).mp h).red.trans (h.red.to_normal e n)

theorem Family.normal_context (hp : Family p) (hq : Family q) (c : T) (n : NF r) :
    Red none (c.fill p) r ↔ Red none (c.fill q) r :=
  ⟨hp.normal_one hq c n,hq.normal_one hp c n⟩

theorem morris (a : Encoding.Code) (s : Nat) : Morris (value a s 0) ref :=
  Family.morris (.input a s 0) (.base 0)

end Fixed
end HOmega

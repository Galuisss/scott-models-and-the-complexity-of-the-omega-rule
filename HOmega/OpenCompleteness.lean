import HOmega.Completeness
import HOmega.ModelSol

namespace HOmega
open Encodable Denumerable Encoding

/-- All equations, with the full compatible closure of β, unsolvables defined
    by absence of a β head normal form, and ω on closed terms. -/
def OpenWord (n : ℕ) : Prop :=
  OpenH (ofNat (T × T) n).1 (ofNat (T × T) n).2

theorem open_word_code (p q : T) : OpenWord (encode (p,q)) ↔ OpenH p q := by
  rw [OpenWord,ofNat_encode]

theorem scope_code (p : T) : p.Scoped (encode p) := by
  induction p with
  | atom => trivial
  | var i =>
    change i < encode (T.var i)
    rw [T.encode_var]
    omega
  | lam p ih => exact ih.mono (Nat.le_trans (Nat.le_of_lt (T.encode_lt_lam p)) (Nat.le_succ _))
  | app p q hp hq =>
    exact ⟨hp.mono (Nat.le_of_lt (T.encode_lt_left _ _)),hq.mono (Nat.le_of_lt (T.encode_lt_right _ _))⟩

theorem bind_scoped {n : ℕ} {p : T} (e : p.Scoped n) : (lams n p).Closed := by
  have more {k : ℕ} (m : ℕ) (z : p.Scoped (k+m)) : (lams m p).Scoped k := by
    induction m generalizing k with
    | zero => exact z
    | succ m ih =>
      exact ih (k := k+1) ((show k+(m+1) = k+1+m by omega) ▸ z)
  apply more (k := 0)
  simpa

theorem binder_iff (n : ℕ) (p q : T) : OpenH p q ↔ OpenH (lams n p) (lams n q) := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [ih,lams,lams]
    exact ⟨.lam,fun e => OpenH.open_model.unbind e.sound.1 e.sound.2.1 e⟩

theorem close_iff (p q : T) {n : ℕ} (hp : p.Scoped n) (hq : q.Scoped n) :
    OpenH p q ↔ H (lams n p) (lams n q) := by
  rw [binder_iff n]
  constructor
  · intro h
    exact (OpenH.closed_iff ⟨bind_scoped hp,h.sound.1⟩ ⟨bind_scoped hq,h.sound.2.1⟩).mp h
  · exact OpenH.model.sound

theorem lams_pr : Primrec₂ lams := by
  have h := Primrec.nat_rec (α := T) (β := T) (g := fun _ v => v.2.lam)
    Primrec.id (T.primrec_lam.comp (Primrec.snd.comp Primrec.snd)).to₂
  apply (h.comp Primrec.snd Primrec.fst).of_eq
  rintro ⟨n,p⟩
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg T.lam ih

theorem open_member : Pi11 OpenWord := by
  let p := fun i => (ofNat (T × T) i).1
  let q := fun i => (ofNat (T × T) i).2
  have hp : Primrec p := Primrec.fst.comp (Primrec.ofNat _)
  have hq : Primrec q := Primrec.snd.comp (Primrec.ofNat _)
  let d := fun i => encode (p i) + encode (q i)
  have hd : Primrec d := Primrec.nat_add.comp (Primrec.encode.comp hp) (Primrec.encode.comp hq)
  have h := pi11_eq (lams_pr.comp hd hp) (lams_pr.comp hd hq)
  convert h using 1
  funext i
  exact propext (close_iff (p i) (q i) ((scope_code _).mono (Nat.le_add_right ..))
    ((scope_code _).mono (Nat.le_add_left ..)))

theorem open_hardness {P : ℕ → Prop} (hp : Pi11 P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ Function.Injective f ∧ ∀ n, P n ↔ OpenWord (f n) := by
  obtain ⟨a,h⟩ := tree_hardness hp
  refine ⟨fun n => encode (equation a n),Primrec.encode.comp (equation_pr a),
    Encodable.encode_injective.comp (equation_inj a),fun n => ?_⟩
  exact (h n).trans ((OpenH.closed_iff (endpoint_ground _ _ _) (endpoint_ground _ _ _)).symm.trans
    (open_word_code _ _).symm)

theorem barendregt_open : Complete OpenWord := by
  refine ⟨open_member, ?_⟩
  intro P hp
  obtain ⟨f,h,_,e⟩ := open_hardness hp
  exact ⟨f,h,e⟩

end HOmega

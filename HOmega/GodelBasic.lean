import HOmega.Syntax
import HOmega.Library

namespace HOmega.T

open Encodable Denumerable

/-- A bijective Gödel numbering. Every immediate subterm has smaller code. -/
def code : T → ℕ
  | .atom => 0
  | .var i => 3*i+1
  | .lam p => 3*p.code+2
  | .app p q => 3*Nat.pair p.code q.code+3

def ofCode : ℕ → T
  | 0 => .atom
  | n+1 =>
    if n%3 = 0 then .var (n/3)
    else if n%3 = 1 then .lam (ofCode (n/3))
    else .app (ofCode (Nat.unpair (n/3)).1) (ofCode (Nat.unpair (n/3)).2)
termination_by n => n
decreasing_by
  all_goals
    have e := Nat.unpair_left_le (n/3)
    have f := Nat.unpair_right_le (n/3)
    omega

@[simp] theorem ofCode_code (p : T) : ofCode p.code = p := by
  induction p with
  | atom => rw [code,ofCode]
  | var i =>
    rw [code,ofCode,ite_eq_left (by omega),show 3*i/3 = i by omega]
  | lam p ih =>
    rw [code,ofCode,ite_eq_right (by omega),ite_eq_left (by omega),
      show (3*p.code+1)/3 = p.code by omega,ih]
  | app p q ih₁ ih₂ =>
    let n := Nat.pair p.code q.code
    rw [code,ofCode,ite_eq_right (by omega),ite_eq_right (by omega),
      show (3*n+2)/3 = n by omega]
    simp only [n,Nat.unpair_pair,ih₁,ih₂]

@[simp] theorem code_ofCode (n : ℕ) : (ofCode n).code = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [ofCode,code]
    | succ n =>
      rw [ofCode]
      split
      · rw [code]
        omega
      split
      · rw [code,ih _ (by omega)]
        omega
      have e := Nat.unpair_left_le (n/3)
      have f := Nat.unpair_right_le (n/3)
      rw [code,ih _ (by omega),ih _ (by omega),Nat.pair_unpair]
      omega

instance denumerable : Denumerable T :=
  Denumerable.ofEquiv ℕ ⟨code, ofCode, ofCode_code, code_ofCode⟩

theorem encode_eq (p : T) : encode p = p.code := rfl
@[simp] theorem encode_atom : encode T.atom = 0 := rfl
@[simp] theorem encode_var (i : ℕ) : encode (T.var i) = 3*i+1 := rfl
@[simp] theorem encode_lam (p : T) : encode (.lam p : T) = 3*encode p+2 := rfl
@[simp] theorem encode_app (p q : T) :
    encode (p ⬝ q) = 3*Nat.pair (encode p) (encode q)+3 := rfl

theorem encode_lt_lam (p : T) : encode p < encode (.lam p : T) := by
  rw [encode_lam]
  omega

theorem encode_lt_left (p q : T) : encode p < encode (p ⬝ q) := by
  rw [encode_app]
  have := Nat.left_le_pair (encode p) (encode q)
  omega

theorem encode_lt_right (p q : T) : encode q < encode (p ⬝ q) := by
  rw [encode_app]
  have := Nat.right_le_pair (encode p) (encode q)
  omega

open Primrec

theorem primrec_var : Primrec T.var := by
  apply Primrec.encode_iff.mp
  exact nat_add.comp (nat_mul.comp (const 3) Primrec.id) (const 1)

theorem primrec_lam : Primrec T.lam := by
  apply Primrec.encode_iff.mp
  exact nat_add.comp (nat_mul.comp (const 3) Primrec.encode) (const 2)

theorem primrec_app : Primrec₂ T.app := by
  apply Primrec₂.encode_iff.mp
  exact nat_add.comp₂ (nat_mul.comp₂ (.const 3)
    (Primrec₂.natPair.comp₂ (Primrec.encode.comp₂ .left) (Primrec.encode.comp₂ .right))) (.const 3)

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

theorem primrec_cases {t : α → T} {a : α → σ} {v : α → ℕ → σ}
    {l : α → T → σ} {ap : α → T × T → σ}
    (ht : Primrec t) (ha : Primrec a) (hv : Primrec₂ v)
    (hl : Primrec₂ l) (hap : Primrec₂ ap) :
    Primrec (fun x => T.casesOn (motive := fun _ => σ) (t x)
      (a x) (v x) (l x) (fun p q => ap x (p,q))) := by
  have c := Primrec.encode.comp ht
  have m := nat_mod.comp c (const 3)
  have n := nat_div.comp (nat_sub.comp c (const 1)) (const 3)
  have z := (Primrec.ofNat T).comp n
  have u := unpair.comp n
  have pair := ((Primrec.ofNat T).comp (fst.comp u)).pair
    ((Primrec.ofNat T).comp (snd.comp u))
  refine (Primrec.ite (Primrec.eq.comp c (const 0)) ha
    (Primrec.ite (Primrec.eq.comp m (const 1)) (hv.comp Primrec.id n)
      (Primrec.ite (Primrec.eq.comp m (const 2)) (hl.comp Primrec.id z)
        (hap.comp Primrec.id pair)))).of_eq ?_
  intro x
  cases t x with
  | atom => simp
  | var i =>
    rw [encode_var,ite_eq_right (by omega),ite_eq_left (by omega),show (3*i+1-1)/3 = i by omega]
    rfl
  | lam p =>
    rw [encode_lam,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      show (3*encode p+2-1)/3 = encode p by omega, ofNat_encode]
    rfl
  | app p q =>
    let k := Nat.pair (encode p) (encode q)
    rw [encode_app,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      show (3*k+3-1)/3 = k by omega]
    simp only [k,Nat.unpair_pair,ofNat_encode]
    rfl

theorem primrec_cases_pred {t : α → T} {a : α → Prop} {v : α → ℕ → Prop}
    {l : α → T → Prop} {ap : α → T × T → Prop}
    (ht : Primrec t) (ha : PrimrecPred a) (hv : PrimrecRel v)
    (hl : PrimrecRel l) (hap : PrimrecRel ap) :
    PrimrecPred (fun x => T.casesOn (motive := fun _ => Prop) (t x)
      (a x) (v x) (l x) (fun p q => ap x (p,q))) := by
  classical
  have h := primrec_cases ht ha.decide hv.decide hl.decide hap.decide
  refine (Primrec.eq.comp h (const true)).of_eq ?_
  intro x
  cases t x <;> simp

end HOmega.T

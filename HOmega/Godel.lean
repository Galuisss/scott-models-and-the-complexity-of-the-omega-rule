import HOmega.GodelFold

namespace HOmega.T

open Primrec

private def raise (n i : ℕ) := if i < n then i else i+1

private theorem up_raise (n : ℕ) : upRen (raise n) = raise (n+1) := by
  funext i
  cases i with
  | zero => simp [raise]
  | succ i =>
    rw [upRen_succ]
    simp [raise,apply_ite (fun x => x + 1)]

private theorem primrec_raise : Primrec₂ (fun x : T => fun n => x.ren (raise n)) := by
  have v : Primrec₂ (fun n i : ℕ => var (raise n i)) :=
    Primrec₂.mk (primrec_var.comp
      (Primrec.ite (nat_lt.comp snd fst) snd (succ.comp snd)))
  refine primrec_fold _ succ (const .atom) v primrec_lam primrec_app
    (fun _ => rfl) (fun _ _ => rfl) ?_ (fun _ _ _ => rfl)
  intro p n
  rw [ren_lam,up_raise]

theorem primrec_shift : Primrec (fun t : T => t.ren Nat.succ) := by
  have e : raise 0 = Nat.succ := by funext i; simp [raise]
  exact (primrec_raise.comp Primrec.id (const 0)).of_eq (fun x => by rw [e]; rfl)

private def slot (n : ℕ) (u : T) (i : ℕ) : T :=
  if i < n then .var i else if i = n then u else .var (i-1)

private theorem up_slot (n : ℕ) (u : T) :
    up (slot n u) = slot (n+1) (u.ren Nat.succ) := by
  funext i
  cases i with
  | zero => simp [slot]
  | succ i =>
    rw [up_succ]
    rcases Nat.lt_trichotomy i n with h|h|h
    · simp [slot,h]
    · simp [slot,h]
    · simp [slot,Nat.not_lt.mpr (Nat.le_of_lt h),Nat.ne_of_gt h,
        Nat.sub_add_cancel (show 1 ≤ i by omega)]

private theorem primrec_slot : Primrec₂ (fun nu : ℕ × T => slot nu.1 nu.2) := by
  apply Primrec₂.mk
  exact Primrec.ite (nat_lt.comp snd (fst.comp fst)) (primrec_var.comp snd)
    (Primrec.ite (Primrec.eq.comp snd (fst.comp fst)) (snd.comp fst)
      (primrec_var.comp (nat_sub.comp snd (const 1))))

theorem primrec_inst : Primrec₂ T.inst := by
  have under : Primrec (fun nu : ℕ × T => (nu.1+1,nu.2.ren Nat.succ)) :=
    (succ.comp fst).pair (primrec_shift.comp snd)
  have h : Primrec₂ (fun x : T => fun nu : ℕ × T => x.sub (slot nu.1 nu.2)) := by
    refine primrec_fold _ under (const .atom) primrec_slot primrec_lam primrec_app
      (fun _ => rfl) (fun _ _ => rfl) ?_ (fun _ _ _ => rfl)
    intro p nu
    rw [sub_lam,up_slot]
  refine (h.comp₂ .left (Primrec₂.pair.comp₂ (.const 0) .right)).of_eq ?_
  intro p u
  have e : slot 0 u = ext u T.var := by
    funext i
    cases i <;> simp [slot]
  exact congrArg (fun s => p.sub s) e

theorem primrec_fill : Primrec₂ T.fill :=
  primrec_fold _ Primrec.id Primrec.id (primrec_var.comp₂ .right) primrec_lam primrec_app
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

private def scopedAt : T → ℕ → Bool
  | .atom, _ => true
  | .var i, n => decide (i < n)
  | .lam p, n => scopedAt p (n+1)
  | .app p q, n => scopedAt p n && scopedAt q n

private theorem scopedAt_spec (p : T) (n : ℕ) : scopedAt p n = true ↔ p.Scoped n := by
  induction p generalizing n <;> simp [scopedAt,Scoped, *]

theorem primrec_scoped : PrimrecRel T.Scoped := by
  have h : Primrec₂ scopedAt :=
    primrec_fold _ succ (const true) nat_lt.swap.decide Primrec.id Primrec.and
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  exact (Primrec.eq.comp₂ h.swap (.const true)).of_eq fun n p => scopedAt_spec p n

theorem primrec_closed : PrimrecPred T.Closed :=
  primrec_scoped.comp (const 0) Primrec.id

theorem primrec_pure : PrimrecPred T.Pure := by
  refine (Primrec.eq.comp (primrec_fill.comp Primrec.id (const (.var 0))) Primrec.id).of_eq ?_
  intro p
  change p.fill (.var 0) = p ↔ p.Pure
  induction p <;> simp [T.fill,T.Pure, *]

theorem primrec_ground : PrimrecPred T.Ground := primrec_closed.and primrec_pure

end HOmega.T

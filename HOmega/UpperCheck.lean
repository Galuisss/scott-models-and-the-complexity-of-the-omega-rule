import HOmega.Godel
import HOmega.HeadTest
import HOmega.FiniteQuery

namespace HOmega
open Encodable Denumerable Primrec

namespace HeadTest

theorem halt_pr : Primrec halt :=
  T.primrec_cases (σ := Bool) (v := fun _ _ => true)
    (l := fun _ _ => false) (ap := fun _ _ => false)
    fst (const true) (.const true) (.const false) (.const false)

theorem step_pr : Primrec step := by
  refine T.primrec_cases (σ := Config) (t := Prod.fst) (a := id) (v := fun c _ => c)
    (l := fun c b => List.casesOn (motive := fun _ => Config) c.2 (b,[])
      (fun q l => (b.inst q, l)))
    (ap := fun c x => (x.1,x.2 :: c.2)) fst Primrec.id .left ?_ ?_
  · exact Primrec.list_casesOn (h := fun (c : Config × T) (u : T × List T) => (c.2.inst u.1,u.2))
      (snd.comp fst) (snd.pair (const []))
      ((T.primrec_inst.comp (snd.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂
  · exact (fst.comp snd).pair (list_cons.comp (snd.comp snd) (snd.comp fst))

theorem success_pr : PrimrecRel success := by
  have it : Primrec₂ run :=
    Primrec.nat_rec (g := fun _ v => step v.2) Primrec.id (step_pr.comp (snd.comp snd)).to₂
  exact Primrec.eq.comp (halt_pr.comp (it.comp (fst.pair (const [])) snd)) (const true)
end HeadTest

namespace Certificate

abbrev Test := T × T × T × ℕ

def holds (g : Oracle) (p q : T) : Prop := g (encode (p,q)) = 0

/-- Nonzero answers carry both an argument distinguishing the applications
    in the proposed relation and a length for a head computation. -/
def check (t : Test) (g : Oracle) : Prop :=
  let (p,q,c,n) := t
  (p.Ground → holds g p p) ∧
  (holds g p q → holds g q p) ∧
  (holds g p q → holds g q c → holds g p c) ∧
  (holds g p q → c.Closed → holds g (c.fill p) (c.fill q)) ∧
  ((p.lam ⬝ q).Ground → holds g (p.lam ⬝ q) (p.inst q)) ∧
  (p.Ground → q.Ground → g (encode (p,q)) = (encode (c,n)).succ →
    c.Ground ∧ ¬holds g (p ⬝ c) (q ⬝ c) ∧
      (HeadTest.success p n ∨ HeadTest.success q n))

theorem local_holds {α : Type} [Primcodable α] {p q : α → T} (hp : Primrec p) (hq : Primrec q) :
    Local fun a g => holds g (p a) (q a) :=
  Local.query (Primrec.encode.comp (hp.pair hq)) (.const 0)

theorem local_check : Local check := by
  have ground := T.primrec_ground
  let p : Test → T := Prod.fst
  let q : Test → T := fun t => t.2.1
  let c : Test → T := fun t => t.2.2.1
  let n : Test → ℕ := fun t => t.2.2.2
  have a : Primrec p := fst
  have b : Primrec q := fst.comp snd
  have z : Primrec c := fst.comp (snd.comp snd)
  have k : Primrec n := snd.comp (snd.comp snd)
  have pq := local_holds a b
  have beta := T.primrec_app.comp (T.primrec_lam.comp a) b
  have witness := Local.query (Primrec.encode.comp (a.pair b))
    (succ.comp (Primrec.encode.comp (z.pair k)))
  have s := HeadTest.success_pr
  have o := Local.base ((s.comp a k).or (s.comp b k))
  have last := (Local.base (ground.comp a)).imp ((Local.base (ground.comp b)).imp
    (witness.imp ((Local.base (ground.comp z)).conj
      ((local_holds (T.primrec_app.comp a z) (T.primrec_app.comp b z)).neg.conj o))))
  exact ((Local.base (ground.comp a)).imp (local_holds a a)).conj <|
    (pq.imp (local_holds b a)).conj <|
    (pq.imp ((local_holds b z).imp (local_holds a z))).conj <|
    (pq.imp ((Local.base (T.primrec_closed.comp z)).imp (local_holds (T.primrec_fill.comp z a) (T.primrec_fill.comp z b)))).conj <|
    ((Local.base (ground.comp beta)).imp (local_holds beta (T.primrec_inst.comp a b))).conj last

end Certificate
end HOmega

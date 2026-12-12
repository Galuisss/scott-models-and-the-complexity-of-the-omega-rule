import HOmega.UpperCheck
import HOmega.Model

namespace HOmega.Certificate
open Encodable Denumerable
variable {p q c : T} {g : Oracle}

theorem counter (h : ∀ t, check t g) (hp : p.Ground) (hq : q.Ground)
    (ne : ¬ holds g p q) :
    ∃ c, c.Ground ∧ ¬ holds g (p ⬝ c) (q ⬝ c) ∧ (Sol p ∨ Sol q) := by
  unfold holds at ne
  generalize he : g (encode (p,q)) = k at ne
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨⟨u,n⟩,e⟩ : ∃ a : T × ℕ, encode a = k :=
      ⟨ofNat (T × ℕ) k, encode_ofNat _⟩
    subst k
    have hh := (h (p,q,u,n)).2.2.2.2.2 hp hq he
    exact ⟨u,hh.1,hh.2.1,hh.2.2.imp (fun z => (HeadTest.sol hp).mpr ⟨n,z⟩)
      (fun z => (HeadTest.sol hq).mpr ⟨n,z⟩)⟩

theorem model (h : ∀ t, check t g) : Model (holds g) where
  refl {p} := (h (p,p,p,0)).1
  symm {p q} := (h (p,q,p,0)).2.1
  trans {p q c} := (h (p,q,c,0)).2.2.1
  ctx {p q c} := (h (p,q,c,0)).2.2.2.1
  beta {b u} := (h (b,u,u,0)).2.2.2.2.1
  uns hp hq np nq := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨_,_,_,z⟩ := counter h hp hq hn
    exact z.elim np nq
  omega hp hq l := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨u,hu,e,_⟩ := counter h hp hq hn
    exact e (l u hu)

private theorem witness (hp : p.Ground) (hq : q.Ground) (hn : ¬H p q) :
    ∃ r : T × ℕ, r.1.Ground ∧ ¬H (p ⬝ r.1) (q ⬝ r.1) ∧
      (HeadTest.success p r.2 ∨ HeadTest.success q r.2) := by
  have arg : ∃ u, u.Ground ∧ ¬H (p ⬝ u) (q ⬝ u) := by
    apply Classical.byContradiction
    exact fun bad => hn (.omega hp hq (fun u hu =>
      Classical.byContradiction (fun hu' => bad ⟨u,hu,hu'⟩)))
  obtain ⟨u,hu,e⟩ := arg
  by_cases sp : Sol p
  · obtain ⟨n,f⟩ := (HeadTest.sol hp).mp sp
    exact ⟨(u,n),hu,e,.inl f⟩
  · have sq := Classical.byContradiction (fun ns => hn (.uns hp hq sp ns))
    obtain ⟨n,f⟩ := (HeadTest.sol hq).mp sq
    exact ⟨(u,n),hu,e,.inr f⟩

theorem certificate : ∃ g, (∀ t, check t g) ∧ (∀ p q, holds g p q ↔ H p q) := by
  classical
  have w (p q : T) : ∃ r : T × ℕ, p.Ground → q.Ground → ¬H p q →
      r.1.Ground ∧ ¬H (p ⬝ r.1) (q ⬝ r.1) ∧
      (HeadTest.success p r.2 ∨ HeadTest.success q r.2) := by
    by_cases e : p.Ground ∧ q.Ground ∧ ¬H p q
    · obtain ⟨r,h⟩ := witness e.1 e.2.1 e.2.2
      exact ⟨r,fun _ _ _ => h⟩
    · exact ⟨(p,0),fun a b c => (e ⟨a,b,c⟩).elim⟩
  let code (x : T × T) := if H x.1 x.2 then 0 else (encode (Classical.choose (w x.1 x.2))).succ
  let g (i : ℕ) := code (ofNat (T × T) i)
  have char (a b : T) : holds g a b ↔ H a b := by
    simp only [holds,g,ofNat_encode,code]
    split <;> simp_all only [Nat.succ_ne_zero,not_false_eq_true,iff_self]
  refine ⟨g,?_,char⟩
  rintro ⟨p,q,c,n⟩
  simp only [check,char]
  refine ⟨H.refl,H.symm,H.trans,fun e hc => e.ctx hc,H.model.beta,?_⟩
  intro hp hq e
  simp only [g,ofNat_encode,code] at e
  split at e
  · contradiction
  next h =>
    have he := Encodable.encode_injective (Nat.succ.inj e)
    have v := Classical.choose_spec (w p q) hp hq h
    rw [he] at v
    exact v

theorem characterize (p q : T) :
    H p q ↔ ∀ g : Oracle, ∃ t : Test, ¬ (¬holds g p q ∧ check t g) := by
  constructor
  · intro h g
    apply Classical.byContradiction
    intro n
    have a (t : Test) := Classical.byContradiction (fun e => n ⟨t,e⟩)
    exact (a (p,p,p,0)).1 ((model (fun t => (a t).2)).sound h)
  · intro ht
    obtain ⟨g,h,e⟩ := certificate
    obtain ⟨t,u⟩ := ht g
    exact (e p q).mp (Classical.byContradiction fun n => u ⟨n,h t⟩)

theorem upper {x y : ℕ → T} (hx : Primrec x) (hy : Primrec y) :
    Pi11 (fun n => H (x n) (y n)) := by
  have e : Local (fun a : ℕ × ℕ => check (ofNat Test a.2)) :=
    local_check.comp ((Primrec.ofNat _).comp Primrec.snd)
  have u := Local.pi11 (((local_holds (hx.comp Primrec.fst) (hy.comp Primrec.fst)).neg.conj e).neg)
  convert u using 1
  funext n
  apply propext
  rw [characterize]
  apply forall_congr'
  intro g
  constructor
  · rintro ⟨t,h⟩
    refine ⟨encode t,?_⟩
    simpa only [ofNat_encode] using h
  · rintro ⟨i,h⟩
    exact ⟨ofNat Test i,h⟩

end HOmega.Certificate

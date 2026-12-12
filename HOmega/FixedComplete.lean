import HOmega.FixedForward
import HOmega.Completeness

namespace HOmega.Fixed
open Encoding Encodable Denumerable

variable {a : Code} {s : Nat}

private theorem live_sol (h : a.mem s) : Sol (value a s 0) := by
  have hy := K_ground.closed.app I_ground.closed
  have e := ((value_branch 0 h).left (K ⬝ I)).red
  let q := (K ⬝ I)
  let t := value a s 1
  have ht : t.Closed := (value_ground a s 1).closed
  refine ⟨[q,K'],I,?_,⟨I_ground,I_nf⟩,?_⟩
  · exact List.forall_mem_cons.mpr ⟨K_ground.app I_ground,by simpa using K'_ground⟩
  · apply (e.left K').trans
    apply (Red.left Red.beta _).trans
    have hu := (value_ground a (a.next s 0) 0).closed
    simp only [Encoding.pair,T.inst,T.sub_lam,T.sub_app,T.sub_var,up_zero,up_succ,
      ext_zero,hu.sub,(value_ground a s (0+1)).closed.sub,hy.ren,omegaT_ground.closed.sub]
    apply (pair_right hu (hy.app (ht.app (hy.app omegaT_ground.closed)))).trans
    exact K_red _ _

private def referenceFlow (f : Flow) : Flow :=
  { f with tail := fun _ => [num 0,num 0]
           payload := by
             intro _ t e
             simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at e
             exact e.symm ▸ (show Ready (num 0) from ⟨num_ground _,num_nf _⟩) }

private theorem marked {f : Flow} {m : Nat → Nat} (b : ∀ k, f.block k = block (m k)) :
    Route (referenceFlow f) (some (B full false)) .atom (B full false) := by
  have e : (B full false).fill .atom = B full false := by
    generalize B full false = t
    induction t <;> simp [*]
  have r : Red (some (B full false)) .atom ((B full false).fill .atom) := by
    rw [e]
    exact .single (.delta rfl)
  refine ⟨?_,Focus.atom _,?_⟩
  · intro u h
    rw [← Option.some.inj h]
    exact B_closed _ _
  · intro k
    have z := project (a := full) (s := 0) (m k) (x := .atom) trivial trivial r
    rw [e,← b] at z
    exact z

private theorem moving (p : Path a) {f : Flow} (t : ∀ k, f.tail k = [num (p.s k),num 0])
    (b : ∀ k, f.block k = block (p.m k)) : Route f none (U a ⬝ U a) (J a) := by
  refine ⟨valid_none, Focus.self (U_ready a).2 (root a).one, ?_⟩
  intro k
  rw [Flow.node,Flow.node,t,t,b,p.next]
  have v := (active (p.live k)).red
  have z := (Red.left (.single (root a).one) _).trans v
  exact ((v.left _).spine _).trans
    (project_at _ ((U_ready a).1.closed.app (U_ready a).1.closed) (p.live k) z)

theorem separate (p : Path a) : ¬H (value a (p.s 0) 0) ref := by
  obtain ⟨f,t,b⟩ := p.stream
  have eq (k : Nat) : f.node (U a ⬝ U a) k = value a (p.s k) 0 := by
    rw [Flow.node,t]; rfl
  have sol (k : Nat) : Sol (f.node (U a ⬝ U a) k) := by
    rw [eq]
    exact live_sol (p.live k)
  have g := Flow.Good.start f none (U a ⬝ U a) 0
  rw [f.start,eq] at g
  intro h
  have v := (Flow.sound rigid (U_ready a).2 (moving p t b) sol h 0).mp g
  exact disjoint (g := f) (marked b) rfl V_ready ⟨_,rfl⟩
    (Encoding.root full false) (U_ready a).2 (ne a) v

theorem reduction (a : Code) (s : Nat) : H (value a s 0) ref ↔ Bar a s := by
  refine ⟨fun e => Classical.byContradiction fun h => ?_,forward⟩
  obtain ⟨p,rfl⟩ := path_of_not_bar h
  exact separate p e

def Class (e : ℕ) : Prop := H (ofNat T e) ref

theorem class_code (p : T) : Class (encode p) ↔ H p ref := by
  rw [Class,ofNat_encode]

theorem hard {P : ℕ → Prop} (hp : Pi11 P) :
    ∃ f : ℕ → T, Primrec f ∧ Function.Injective f ∧
      (∀ n, (f n).Ground ∧ Bohm.EqBT (f n) ref) ∧ (∀ n, P n ↔ H (f n) ref) := by
  obtain ⟨a,r⟩ := compile_pi11 hp
  refine ⟨fun n => value a (Nat.pair n 0) 0,?_,?_,
    (fun n => ⟨value_ground ..,bohm _ _⟩),fun n => (r n).trans (reduction a _).symm⟩
  · exact T.primrec_app.comp (T.primrec_app.comp (.const _) (num_pr.comp paired_index)) (.const _)
  · intro i j h
    exact paired_index_inj (num_inj (T.app.inj (T.app.inj h).1).2)

theorem master : Pi11 Class ∧ ∀ P, Pi11 P →
    ∃ f : ℕ → ℕ, Primrec f ∧ Function.Injective f ∧
      (∀ n, (ofNat T (f n)).Ground ∧ Bohm.EqBT (ofNat T (f n)) ref) ∧
      (∀ n, P n ↔ Class (f n)) := by
  refine ⟨pi11_eq (Primrec.ofNat T) (.const ref),?_⟩
  intro P hp
  obtain ⟨f,r,i,b,c⟩ := hard hp
  refine ⟨fun n => encode (f n),Primrec.encode.comp r,Encodable.encode_injective.comp i,
    fun n => ?_,fun n => (c n).trans (class_code _).symm⟩
  rw [ofNat_encode]
  exact b n

theorem complete : Complete Class := by
  refine ⟨master.1,?_⟩
  intro P hp
  obtain ⟨f,r,_,_,c⟩ := master.2 P hp
  exact ⟨f,r,c⟩

end HOmega.Fixed

import HOmega.OpenCompleteness
import HOmega.Examples
import HOmega.Universal
import HOmega.ArithmeticSet
import HOmega.MachineOpenRigid

namespace HOmega

/-- Completeness with the universal set quantifier and mathlib reducibility. -/
def CompleteSet (Q : ℕ → Prop) : Prop :=
  SetPi11 Q ∧ ∀ P, SetPi11 P → OneOneReducible P Q

theorem complete_closed : CompleteSet Word := by
  refine ⟨(setPi11_iff _).mpr membership,fun _ h => ?_⟩
  exact one_one_complete.2 _ ((setPi11_iff _).mp h)

theorem complete_open : CompleteSet OpenWord := by
  refine ⟨(setPi11_iff _).mpr open_member,fun _ h => ?_⟩
  obtain ⟨f,p,i,e⟩ := open_hardness ((setPi11_iff _).mp h)
  exact ⟨f,p.to_comp,i,e⟩

theorem complete_class : CompleteSet Fixed.Class := by
  refine ⟨(setPi11_iff _).mpr Fixed.master.1,fun _ h => ?_⟩
  obtain ⟨f,p,i,_,e⟩ := Fixed.master.2 _ ((setPi11_iff _).mp h)
  exact ⟨f,p.to_comp,i,e⟩

/-- A single reference term works for all predicates. The entire image is in
    the Böhm tree class of that term, for positive and negative instances alike. -/
theorem fixed_class :
    ∃ t : T, t.Ground ∧ SetPi11 (fun k => H (Denumerable.ofNat T k) t) ∧
      ∀ P, SetPi11 P → ∃ f : ℕ → T, Primrec f ∧ Function.Injective f ∧
        (∀ i, (f i).Ground ∧ Bohm.EqBT (f i) t) ∧ (∀ i, P i ↔ H (f i) t) :=
  ⟨Fixed.ref, Fixed.ref_ground, complete_class.1, fun _ h => Fixed.hard ((setPi11_iff _).mp h)⟩

/-- A fixed normal function and a fixed reference argument. The other argument
    is a Scott numeral. All finite β-normal results agree even in open contexts. -/
theorem single_function :
    ∃ f : T, ∃ j : ℕ, Ready f ∧ (∃ b, f = .lam b) ∧
      (∀ n, Bohm.EqBT (f ⬝ Encoding.num n) Fixed.ref) ∧
      (∀ n (c r : T), BNF r →
        (BetaRed (c.fill (f ⬝ Encoding.num n)) r ↔ BetaRed (c.fill Fixed.ref) r)) ∧
      CompleteSet (fun n => H (f ⬝ Encoding.num n) (f ⬝ Encoding.num j)) := by
  obtain ⟨u,f,j,w⟩ := Universal.master
  refine ⟨f,j,w.normal,w.abstraction,w.same_tree,w.observations,
    (setPi11_iff _).mpr w.slice.1,?_⟩
  intro P hp
  obtain ⟨g,c,i,e⟩ := w.slice.2 P ((setPi11_iff _).mp hp)
  exact ⟨g,c.to_comp,i,e⟩

end HOmega

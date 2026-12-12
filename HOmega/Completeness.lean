import HOmega.Hardness
import HOmega.UpperModel

namespace HOmega

theorem pi11_eq {x y : ℕ → T} (hx : Primrec x) (hy : Primrec y) :
    Pi11 (fun n => H (x n) (y n)) :=
  Certificate.upper hx hy

theorem membership : Pi11 Word :=
  pi11_eq (Primrec.fst.comp (Primrec.ofNat (T × T))) (Primrec.snd.comp (Primrec.ofNat (T × T)))

/-- Barendregt's completeness conjecture for the sensible ω-rule. -/
theorem barendregt : Complete Word := by
  refine ⟨membership, ?_⟩
  intro P hp
  obtain ⟨f,h,_,e⟩ := hardness hp
  exact ⟨f,h,e⟩

theorem one_one_complete : Pi11 Word ∧ ∀ P, Pi11 P → OneOneReducible P Word := by
  refine ⟨membership, ?_⟩
  intro P hp
  obtain ⟨f,h,i,e⟩ := hardness hp
  exact ⟨f,h.to_comp,i,e⟩

theorem many_one_complete : Pi11 Word ∧ ∀ P, Pi11 P → ManyOneReducible P Word := by
  refine ⟨membership, ?_⟩
  intro P hp
  obtain ⟨f,h,e⟩ := barendregt.2 P hp
  exact ⟨f,h.to_comp,e⟩

end HOmega

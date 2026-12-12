import HOmega.Arithmetic

namespace HOmega

open Primrec

/-- First-order arithmetic relative to a subset of the natural numbers. -/
inductive SetArithmetic : (ℕ → Set ℕ → Prop) → Prop
  | base {p : ℕ → Prop} : PrimrecPred p → SetArithmetic (fun a _ => p a)
  | member {i : ℕ → ℕ} : Primrec i → SetArithmetic (fun a X => i a ∈ X)
  | neg {p} : SetArithmetic p → SetArithmetic (fun a X => ¬p a X)
  | conj {p q} : SetArithmetic p → SetArithmetic q → SetArithmetic (fun a X => p a X ∧ q a X)
  | ex {r : ℕ → ℕ → Set ℕ → Prop} :
      SetArithmetic (fun a => r a.unpair.1 a.unpair.2) → SetArithmetic (fun a X => ∃ i, r a i X)

/-- A universal quantifier over subsets of ℕ with an arithmetical matrix. -/
def SetPi11 (P : ℕ → Prop) : Prop :=
  ∃ q, SetArithmetic q ∧ ∀ a, P a ↔ ∀ X : Set ℕ, q a X

namespace SetArithmetic

variable {p q : ℕ → Set ℕ → Prop}

theorem of_iff (h : SetArithmetic p) (e : ∀ a X, p a X ↔ q a X) : SetArithmetic q := by
  have a : p = q := funext fun i => funext fun X => propext (e i X)
  exact a ▸ h

theorem imp (h : SetArithmetic p) (k : SetArithmetic q) :
    SetArithmetic (fun a X => p a X → q a X) :=
  (h.conj k.neg).neg.of_iff (by intro a X; simp [not_and])

theorem iff (h : SetArithmetic p) (k : SetArithmetic q) :
    SetArithmetic (fun a X => p a X ↔ q a X) :=
  ((h.imp k).conj (k.imp h)).of_iff
    (fun _ _ => ⟨fun u => ⟨u.1,u.2⟩,fun u => ⟨u.mp,u.mpr⟩⟩)

theorem all {r : ℕ → ℕ → Set ℕ → Prop}
    (h : SetArithmetic (fun a => r a.unpair.1 a.unpair.2)) :
    SetArithmetic (fun a X => ∀ i, r a i X) :=
  (SetArithmetic.ex (r := fun n i X => ¬r n i X) h.neg).neg.of_iff (by intro a X; simp)

def zeros (g : Oracle) : Set ℕ := {i | g i = 0}

theorem zeros_surjective : Function.Surjective zeros := by
  classical
  intro X
  refine ⟨fun i => if i ∈ X then 0 else 1, ?_⟩
  ext i
  by_cases h : i ∈ X <;> simp [zeros,h]

theorem by_function (h : SetArithmetic p) : Arithmetic (fun a g => p a (zeros g)) := by
  induction h with
  | base b => exact .base b
  | member i => exact .query i (.const 0)
  | neg _ ih => exact .neg ih
  | conj _ _ ih ik => exact .conj ih ik
  | @ex r _ ih => exact .ex (r := fun n i g => r n i (zeros g)) ih

def graph (g : Oracle) : Set ℕ := {z | g z.unpair.1 = z.unpair.2}

/-- Every row contains exactly one point. -/
def IsGraph (X : Set ℕ) := ∀ i, ∃ j, ∀ k, Nat.pair i k ∈ X ↔ j = k

theorem graph_spec (g : Oracle) : IsGraph (graph g) := by
  intro i
  exact ⟨g i,fun k => by simp [graph]⟩

theorem IsGraph.realize {X : Set ℕ} (h : IsGraph X) : ∃ g, graph g = X := by
  refine ⟨fun i => (h i).choose,?_⟩
  ext z
  exact ((h z.unpair.1).choose_spec z.unpair.2).symm.trans (by rw [Nat.pair_unpair])

theorem isGraph_arithmetic : SetArithmetic (fun _ X => IsGraph X) := by
  apply SetArithmetic.all (r := fun _ i X => ∃ j, ∀ k, Nat.pair i k ∈ X ↔ j = k)
  apply SetArithmetic.ex (r := fun a j X => ∀ k, Nat.pair a.unpair.2 k ∈ X ↔ j = k)
  apply SetArithmetic.all (r := fun a k X => Nat.pair a.unpair.1.unpair.2 k ∈ X ↔
    a.unpair.2 = k)
  have l := fst.comp unpair
  have r := snd.comp unpair
  exact SetArithmetic.iff (.member (Primrec₂.natPair.comp (r.comp (l.comp l)) r))
    (.base (Primrec.eq.comp (r.comp l) r))

end SetArithmetic

open SetArithmetic

/-- On graphs, a function query is one membership test at a paired index. -/
theorem Arithmetic.by_set {p : ℕ → Oracle → Prop} (h : Arithmetic p) :
    ∃ q, SetArithmetic q ∧ ∀ a g, p a g ↔ q a (graph g) := by
  induction h with
  | base b => exact ⟨_,.base b,fun _ _ => Iff.rfl⟩
  | query i z =>
    exact ⟨_,.member (Primrec₂.natPair.comp i z),fun _ _ => by simp [graph]⟩
  | neg _ ih =>
    obtain ⟨s,u,e⟩ := ih
    exact ⟨_,.neg u,fun a g => not_congr (e a g)⟩
  | conj _ _ ih ik =>
    obtain ⟨s,u,e⟩ := ih
    obtain ⟨t,v,f⟩ := ik
    exact ⟨_,.conj u v,fun a g => and_congr (e a g) (f a g)⟩
  | @ex r _ ih =>
    obtain ⟨s,u,e⟩ := ih
    refine ⟨_,SetArithmetic.ex (r := fun a i => s (Nat.pair a i)) ?_,?_⟩
    · exact u.of_iff (by intro a X; simp)
    · intro a g
      exact exists_congr fun i => by simpa only [Nat.unpair_pair] using e (Nat.pair a i) g

theorem setPi11_iff_arithmetic (p : ℕ → Prop) : SetPi11 p ↔ ArithmeticPi11 p := by
  constructor
  · rintro ⟨r,h,e⟩
    refine ⟨_,h.by_function,?_⟩
    intro a
    exact (e a).trans ⟨fun f g => f (zeros g),fun f X => by
      obtain ⟨g,rfl⟩ := zeros_surjective X
      exact f g⟩
  · rintro ⟨r,h,e⟩
    obtain ⟨s,b,k⟩ := h.by_set
    refine ⟨_,isGraph_arithmetic.imp b,?_⟩
    intro a
    rw [e a]
    constructor
    · intro t X hX
      obtain ⟨g,rfl⟩ := hX.realize
      exact (k a g).mp (t g)
    · intro t g
      exact (k a g).mpr (t (graph g) (graph_spec g))

theorem setPi11_iff (p : ℕ → Prop) : SetPi11 p ↔ Pi11 p :=
  (setPi11_iff_arithmetic p).trans (pi11_iff_arithmetic p).symm

theorem complete_iff_set (q : ℕ → Prop) :
    Complete q ↔ SetPi11 q ∧
      ∀ p, SetPi11 p → ∃ f : ℕ → ℕ, Primrec f ∧ ∀ n, p n ↔ q (f n) := by
  simp only [Complete,setPi11_iff]

end HOmega

module

public import Scott.Maps

@[expose] public section

/-! A directed family of continuous truncations of a recursive test on numerals. -/

namespace Scott

universe u

open scoped Classical

variable {D : Type u} [CompletePartialOrder D]

/-- Upper bounds on continuous observations of a tail also hold at its limit points. -/
private def inTail (n : ℕ → D) (i : ℕ) (y : D) : Prop :=
  ∀ (f : D → D), ScottContinuous f → ∀ b, (∀ k, i ≤ k → f (n k) ≤ b) → f y ≤ b

private theorem inTail_down {n : ℕ → D} {i : ℕ} {x y : D}
    (hy : inTail n i y) (hx : x ≤ y) : inTail n i x :=
  fun f hf b h => (hf.monotone hx).trans (hy f hf b h)

private theorem inTail_antitone {n : ℕ → D} {i j : ℕ} {y : D}
    (hij : i ≤ j) (hy : inTail n j y) : inTail n i y :=
  fun f hf b h => hy f hf b (fun k hk => h k (hij.trans hk))

private theorem inTail_lub {n : ℕ → D} {i : ℕ} {s : Set D} {x : D}
    (hne : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) (hx : IsLUB s x)
    (hs : ∀ y ∈ s, inTail n i y) : inTail n i x := by
  intro f hf b h
  refine (hf hne hd hx).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hs y hy f hf b h

private theorem tail_compare (M : Model D) (n : ℕ → D) (K L : D)
    (hsame : ∀ i, M.app (n i) (n i) = K)
    (hdiff : ∀ i j, j < i → M.app (n i) (n j) = L) {y : D}
    (hy : ∀ i, inTail n i y) : M.app y y ≤ K ∧ M.app y y ≤ L := by
  have hdiag : ScottContinuous (fun x => M.app x x) :=
    (ScottContinuous.id.prodMk ScottContinuous.id).comp M.sc_app
  constructor
  · exact hy 0 _ hdiag _ (fun i _ => (hsame i).le)
  · refine hy 0 _ (M.sc_right y) L (fun i _ => ?_)
    exact hy (i + 1) _ (M.sc_left (n i)) L
      (fun j hj => (hdiff j i hj).le)

variable (M : Model D) (n : ℕ → D) (g a : D)

private noncomputable def truncateAt (i : ℕ) (y : D) : D :=
  if inTail n i y then M.app a (M.app g y) else M.app g y

private theorem truncate_le (hsmall : ∀ y, M.app a y ≤ y ∧ M.app a y ≤ a)
    (i : ℕ) (y : D) : truncateAt M n g a i y ≤ M.app g y := by
  unfold truncateAt
  split
  · exact (hsmall _).1
  · exact le_rfl

private theorem truncate_cont (hsmall : ∀ y, M.app a y ≤ y ∧ M.app a y ≤ a)
    (i : ℕ) : ScottContinuous (truncateAt M n g a i) := by
  intro s hne hd x hx
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    by_cases h : inTail n i x
    · rw [truncateAt, truncateAt, ite_eq_left h, ite_eq_left (inTail_down h (hx.1 hy))]
      exact M.app_mono le_rfl (M.app_mono le_rfl (hx.1 hy))
    · exact (truncate_le M n g a hsmall i y).trans
        ((M.app_mono le_rfl (hx.1 hy)).trans_eq (ite_eq_right h).symm)
  · intro b hb
    by_cases h : inTail n i x
    · rw [truncateAt, ite_eq_left h]
      refine (((M.sc_right g).comp (M.sc_right a)) hne hd hx).2 ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyb := hb (Set.mem_image_of_mem _ hy)
      rw [truncateAt, ite_eq_left (inTail_down h (hx.1 hy))] at hyb
      exact hyb
    · rw [truncateAt, ite_eq_right h]
      have hex : ∃ v ∈ s, ¬ inTail n i v := by
        by_contra! hp
        exact h (inTail_lub hne hd hx hp)
      obtain ⟨v, hv, hvn⟩ := hex
      refine (M.sc_right g hne hd hx).2 ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, hyw, hvw⟩ := hd y hy v hv
      have hwb := hb (Set.mem_image_of_mem _ hw)
      have hwn : ¬ inTail n i w := fun he => hvn (inTail_down he hvw)
      rw [truncateAt, ite_eq_right hwn] at hwb
      exact (M.app_mono le_rfl hyw).trans hwb

private noncomputable def tailCut (hsmall : ∀ y, M.app a y ≤ y ∧ M.app a y ≤ a)
    (i : ℕ) : SC D D :=
  ⟨truncateAt M n g a i, truncate_cont M n g a hsmall i⟩

private theorem tailCut_mono (hsmall : ∀ y, M.app a y ≤ y ∧ M.app a y ≤ a) :
    Monotone (tailCut M n g a hsmall) := by
  intro i j hij y
  change truncateAt M n g a i y ≤ truncateAt M n g a j y
  by_cases h : inTail n j y
  · rw [truncateAt, truncateAt, ite_eq_left h, ite_eq_left (inTail_antitone hij h)]
  · exact (truncate_le M n g a hsmall i y).trans_eq (ite_eq_right h).symm

private theorem tailCut_lub (hsmall : ∀ y, M.app a y ≤ y ∧ M.app a y ≤ a)
    (hfix : ∀ y, (∀ i, inTail n i y) → M.app a (M.app g y) = M.app g y) :
    IsLUB (Set.range (tailCut M n g a hsmall)) (M.F g) := by
  constructor
  · rintro _ ⟨i, rfl⟩ y
    exact truncate_le M n g a hsmall i y
  · intro b hb y
    have h (i : ℕ) : truncateAt M n g a i y ≤ b.val y :=
      (show (tailCut M n g a hsmall i).val ≤ b.val from hb (Set.mem_range_self i)) y
    by_cases hy : ∀ i, inTail n i y
    · have h0 := h 0
      rw [truncateAt, ite_eq_left (hy 0), hfix y hy] at h0
      exact h0
    · obtain ⟨i, hi⟩ := not_forall.mp hy
      have hi' := h i
      rw [truncateAt, ite_eq_right hi] at hi'
      exact hi'

private theorem cut_bound (I : D)
    (hg : ∀ i, M.app g (n i) = I)
    (hsmall : ∀ y, M.app a y ≤ y ∧ M.app a y ≤ a)
    (hI : ∀ y, M.app I y = y) (t : D → ℕ → D)
    (step : ∀ z i, t z i = M.app (M.app z (n i)) (t z (i + 1)))
    (i : ℕ) : t (M.G (tailCut M n g a hsmall i)) 0 ≤ a := by
  let z := M.G (tailCut M n g a hsmall i)
  have heq (k : ℕ) : M.app z (n k) = truncateAt M n g a i (n k) :=
    M.beta (tailCut M n g a hsmall i) (n k)
  have stop (k : ℕ) (hk : inTail n i (n k)) : t z k ≤ a := by
    rw [step, heq, truncateAt, ite_eq_left hk]
    exact (M.app_mono (hsmall _).2 le_rfl).trans (hsmall _).2
  have hb (m k : ℕ) (h : k + m = i) : t z k ≤ a := by
    induction m generalizing k with
    | zero =>
      have hk : i ≤ k := (Nat.add_zero k ▸ h.symm).le
      exact stop k (fun _ _ _ hf => hf k hk)
    | succ m ih =>
      by_cases hk : inTail n i (n k)
      · exact stop k hk
      · rw [step, heq, truncateAt, ite_eq_right hk, hg, hI]
        exact ih (k + 1) ((Nat.succ_add k m).trans h)
  exact hb i 0 (Nat.zero_add i)

/-- Truncation at a numeral tail bounds a recursive call by the projection value. -/
theorem tail_bound (M : Model D) (n : ℕ → D) (K L I g a : D)
    (hsame : ∀ i, M.app (n i) (n i) = K)
    (hdiff : ∀ i j, j < i → M.app (n i) (n j) = L)
    (g_eta : M.G (M.F g) = g)
    (hg : ∀ i, M.app g (n i) = I)
    (hguard : ∀ y, M.app y y ≤ K → M.app y y ≤ L → M.app a (M.app g y) = M.app g y)
    (hsmall : ∀ y, M.app a y ≤ y ∧ M.app a y ≤ a)
    (hI : ∀ y, M.app I y = y)
    (t : D → ℕ → D)
    (ht : ScottContinuous (fun z => t z 0))
    (step : ∀ z i, t z i = M.app (M.app z (n i)) (t z (i + 1))) :
    t g 0 ≤ a := by
  have hfix (y : D) (hy : ∀ i, inTail n i y) :
      M.app a (M.app g y) = M.app g y := by
    obtain ⟨hk, hl⟩ := tail_compare M n K L hsame hdiff hy
    exact hguard y hk hl
  have hne := Set.range_nonempty (tailCut M n g a hsmall)
  have hd := (tailCut_mono M n g a hsmall).directed_le.directedOn_range
  have hl := (M.contG.comp ht) hne hd (tailCut_lub M n g a hsmall hfix)
  rw [← g_eta]
  refine hl.2 ?_
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact cut_bound M n g a I hg hsmall hI t step i

/-- The abstractions of the tail cuts increase to the guard. Each cut returns either
the original value or the projection on numerals, and the projection on its whole tail. -/
theorem tail_approximants (M : Model D) (n : ℕ → D) (K L I g a : D)
    (hsame : ∀ i, M.app (n i) (n i) = K)
    (hdiff : ∀ i j, j < i → M.app (n i) (n j) = L)
    (g_eta : M.G (M.F g) = g)
    (hg : ∀ i, M.app g (n i) = I)
    (hguard : ∀ y, M.app y y ≤ K → M.app y y ≤ L → M.app a (M.app g y) = M.app g y)
    (hsmall : ∀ y, M.app a y ≤ y ∧ M.app a y ≤ a)
    (haI : M.app a I = a) :
    ∃ c : ℕ → D, Monotone c ∧ IsLUB (Set.range c) g ∧
      (∀ i j, M.app (c i) (n j) = I ∨ M.app (c i) (n j) = a) ∧
      (∀ i j, i ≤ j → M.app (c i) (n j) = a) := by
  have hfix (y : D) (hy : ∀ i, inTail n i y) :
      M.app a (M.app g y) = M.app g y := by
    obtain ⟨hk, hl⟩ := tail_compare M n K L hsame hdiff hy
    exact hguard y hk hl
  let cuts := tailCut M n g a hsmall
  have hm : Monotone cuts := tailCut_mono M n g a hsmall
  have heq (i j : ℕ) :
      M.app (M.G (cuts i)) (n j) = if inTail n i (n j) then a else I := by
    rw [M.beta]
    change truncateAt M n g a i (n j) = _
    rw [truncateAt, hg, haI]
  refine ⟨M.G ∘ cuts, M.contG.monotone.comp hm, ?_, ?_, ?_⟩
  · have h := M.contG (Set.range_nonempty cuts) hm.directed_le.directedOn_range
      (tailCut_lub M n g a hsmall hfix)
    rw [g_eta, ← Set.range_comp] at h
    exact h
  · intro i j
    rw [Function.comp_apply, heq]
    split <;> simp
  · intro i j hij
    rw [Function.comp_apply, heq, ite_eq_left]
    exact fun _ _ _ hb => hb j hij

end Scott

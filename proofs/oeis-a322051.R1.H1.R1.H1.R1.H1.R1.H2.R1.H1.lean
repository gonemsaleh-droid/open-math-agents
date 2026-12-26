import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @gonemsaleh-droid (Saleh Ghneim)
-- The diagonal frontier evolves by exclusive-or. Doubling time cancels
-- the two middle contributions and leaves only the extreme shifts.
namespace GhneimDiagonal
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

lemma speed (t : ℕ) (p : ℤ × ℤ) (hp : p ∈ gen t) :
    p.1 + p.2 ≤ 3 * (t : ℤ) := by
  induction t generalizing p with
  | zero =>
    simp [gen] at hp
    subst p
    simp
  | succ t ih =>
    rcases (mem_gen_succ t p).mp hp with h | ⟨⟨a, ha, h⟩, _⟩
    · have := ih p h
      omega
    · have := ih a ha
      rw [mem_nbrs'] at h
      omega

def onLine (t : ℕ) (x : ℤ) : Prop := (x, 3 * (t : ℤ) - x) ∈ gen t

lemma step (t : ℕ) (x : ℤ) :
    onLine (t+1) x ↔ ¬ (onLine t (x-1) ↔ onLine t (x-2)) := by
  let c : ℤ × ℤ := (x, 3 * ((t : ℤ) + 1) - x)
  let a : ℤ × ℤ := (x-1, 3 * (t : ℤ) - (x-1))
  let b : ℤ × ℤ := (x-2, 3 * (t : ℤ) - (x-2))
  have old : c ∉ gen t := by
    intro h
    have := speed t c h
    dsimp [c] at this
    omega
  have ac : a ∈ nbrs c := by rw [mem_nbrs']; dsimp [a,c]; omega
  have bc : b ∈ nbrs c := by rw [mem_nbrs']; dsimp [b,c]; omega
  have ca : c ∈ nbrs a := by rw [mem_nbrs']; dsimp [c,a]; omega
  have cb : c ∈ nbrs b := by rw [mem_nbrs']; dsimp [c,b]; omega
  have ne : a ≠ b := by simp [a,b]
  have only (p : ℤ × ℤ) (h : p ∈ nbrs c) (hp : p ∈ gen t) : p = a ∨ p = b := by
    have := speed t p hp
    rw [mem_nbrs'] at h
    dsimp [c] at h
    simp only [a,b,Prod.ext_iff]
    omega
  unfold onLine
  rw [Nat.cast_add, Nat.cast_one]
  change c ∈ gen (t+1) ↔ ¬ (a ∈ gen t ↔ b ∈ gen t)
  rw [mem_gen_succ, or_iff_right old, Finset.card_eq_one]
  constructor
  · rintro ⟨_, _, q, hq⟩ he
    have uq (p : ℤ × ℤ) : p ∈ nbrs c ∧ p ∈ gen t ↔ p = q := by
      rw [← Finset.mem_filter, hq, Finset.mem_singleton]
    obtain ⟨h, hp⟩ := (uq q).mpr rfl
    have ha : a ∈ gen t := by
      rcases only q h hp with rfl | rfl
      · exact hp
      · exact he.mpr hp
    exact ne (((uq a).mp ⟨ac, ha⟩).trans ((uq b).mp ⟨bc, he.mp ha⟩).symm)
  · intro he
    by_cases ha : a ∈ gen t
    · have hb : b ∉ gen t := fun h => he (iff_of_true ha h)
      refine ⟨⟨a,ha,ca⟩, old, a, ?_⟩
      ext p
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨h,hp⟩ => (only p h hp).resolve_right (fun e => hb (e ▸ hp)),
        fun e => e.symm ▸ And.intro ac ha⟩
    · have hb : b ∈ gen t := by by_contra h; exact he (iff_of_false ha h)
      refine ⟨⟨b,hb,cb⟩, old, b, ?_⟩
      ext p
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨h,hp⟩ => (only p h hp).resolve_left (fun e => ha (e ▸ hp)),
        fun e => e.symm ▸ And.intro bc hb⟩

lemma jump (n t : ℕ) (x : ℤ) :
    onLine (t + 2^n) x ↔
      ¬ (onLine t (x - 2^n) ↔ onLine t (x - 2 * 2^n)) := by
  induction n generalizing t x with
  | zero => simpa using step t x
  | succ n ih =>
    rw [show t + 2^(n+1) = t + 2^n + 2^n by ring, ih, ih, ih]
    rw [show x - 2^n - 2^n = x - 2^(n+1) by ring,
        show x - 2^n - 2 * 2^n = x - 2 * 2^n - 2^n by ring,
        show x - 2 * 2^n - 2 * 2^n = x - 2 * 2^(n+1) by ring]
    tauto

lemma tips (n : ℕ) (p : ℤ × ℤ) (hp : p ∈ gen (2^n))
    (h : p.1 + p.2 = 3 * (2:ℤ)^n) :
    p ∈ ({((2:ℤ)^n, 2 * 2^n), (2 * 2^n, 2^n)} : Finset (ℤ × ℤ)) := by
  have hline : onLine (0 + 2^n) p.1 := by
    unfold onLine
    rw [zero_add, Nat.cast_pow, Nat.cast_ofNat,
        show 3 * (2:ℤ)^n - p.1 = p.2 by omega]
    exact hp
  rw [jump] at hline
  simp only [onLine, gen, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero] at hline
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

end GhneimDiagonal

open OMA.S_oeis_a322051 GhneimDiagonal
theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro d hd C N
  let n := N + C * 2
  refine ⟨n, by unfold n; omega, ?_⟩
  let T : Finset (ℤ × ℤ) := {((2:ℤ)^n, 2 * 2^n), (2 * 2^n, 2^n)}
  have hT : T.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have sub : ((gen (2^n) \ gen (2^n-1)).filter
      (fun p => p.1 + p.2 + d = 3 * (2:ℤ)^n)) ⊆ T := by
    intro p hp
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hp
    have h := (Finset.mem_sdiff.mp hmem).1
    have hspeed := speed _ p h
    rw [Nat.cast_pow, Nat.cast_ofNat] at hspeed
    exact tips n p h (by omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left C ((Finset.card_le_card sub).trans hT))
  exact lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_two_pow_self (n := n))

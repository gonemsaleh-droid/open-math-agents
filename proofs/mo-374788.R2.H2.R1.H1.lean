import OMAReductions.R_mo_374788_R2_H2_R1
import Mathlib.NumberTheory.Multiplicity
-- Step mo-374788.R2.H2.R1.H1
-- Credit: @gonemsaleh-droid (Saleh Ghneim)
-- Related: @NicholasWierenga, reductions/mo-374788.R1.lean.
-- Direct descent on positive exponents, including k = 1.
namespace Ghneim374788
open OMA.S_mo_374788 (a)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem checkSmall : ∀ i : Fin 301, 2 ≤ i.val →
    ¬ i.val ^ 2 ∣ (2 : ℕ) ^ (i.val - 1) - 1 := by
  decide +kernel

theorem growth {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 1 ≤ k)
    (hc : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1) :
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have oddp := hp.odd_of_ne_two ho
  have nd : ¬ p ∣ 2 := by
    intro h
    exact ho (le_antisymm (Nat.le_of_dvd (by decide : 0 < 2) h) hp.two_le)
  have cop := (hp.coprime_iff_not_dvd.mpr nd).symm
  have nz (m : ℕ) (hm : 0 < m) : 2 ^ m - 1 ≠ (0 : ℕ) := by
    have : 1 < (2 : ℕ) ^ m := one_lt_pow₀ (by decide) hm.ne'
    omega
  have modiff (q m : ℕ) : q ∣ (2 : ℕ) ^ m - 1 ↔ 1 ≡ 2 ^ m [MOD q] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow' m 1)).symm
  have lift (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (h : p ∣ 2 ^ u - 1) :
      padicValNat p (2 ^ (u * v) - 1) =
        padicValNat p (2 ^ u - 1) + padicValNat p v := by
    have hpow : 1 < (2 : ℕ) ^ u := one_lt_pow₀ (by decide) hu.ne'
    have hnot : ¬ p ∣ 2 ^ u := fun h' => nd (hp.dvd_of_dvd_pow h')
    simpa only [pow_mul, one_pow] using
      (padicValNat.pow_sub_pow oddp hpow h hnot hv.ne')
  have descend (m : ℕ) (hm : 0 < m) (h : p ^ (k+1) ∣ 2 ^ m - 1) : p ∣ m := by
    by_contra hbad
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have base : p ∣ 2 ^ (p-1) - 1 := by
      rw [modiff, ← Nat.totient_prime hp]
      exact (Nat.ModEq.pow_totient cop).symm
    have h2 : p ^ 2 ∣ 2 ^ ((p-1)*m) - 1 := by
      apply dvd_trans (pow_dvd_pow p (show 2 ≤ k+1 by omega))
      rw [modiff, mul_comm, pow_mul]
      simpa only [one_pow] using ((modiff _ _).mp h).pow (p-1)
    rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one (nz _ (Nat.mul_pos hpos hm)),
      lift _ _ hpos hm base, padicValNat.eq_zero_of_not_dvd hbad, add_zero] at h2
    exact hc ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one (nz _ hpos)).mpr h2)
  have scaled (m : ℕ) (hm : 0 < m) (h : p ∣ 2 ^ m - 1) :
      p ^ (k+1) ∣ 2 ^ (p*m) - 1 ↔ p ^ k ∣ 2 ^ m - 1 := by
    rw [mul_comm p m, Nat.pow_dvd_iff_le_padicValNat hp.ne_one (nz _ (Nat.mul_pos hm hp.pos)),
      lift _ _ hm hp.pos h, padicValNat.self hp.one_lt,
      Nat.pow_dvd_iff_le_padicValNat hp.ne_one (nz _ hm)]
    omega
  let S (j : ℕ) := {m : ℕ | 1 ≤ m ∧ p ^ j ∣ 2 ^ m - 1}
  have mem (j : ℕ) : sInf (S j) ∈ S j := by
    apply Nat.sInf_mem
    exact ⟨(p ^ j).totient, Nat.totient_pos.mpr (pow_pos hp.pos j),
      (modiff _ _).mpr (Nat.ModEq.pow_totient (cop.pow_right j)).symm⟩
  have idx (j : ℕ) : a ((p ^ j - 1) / 2) = sInf (S j) := by
    obtain ⟨t, ht⟩ := (show Odd (p ^ j) from oddp.pow)
    unfold a
    rw [show 2 * ((p ^ j - 1) / 2) + 1 = p ^ j by omega]
  rw [idx, idx]
  apply le_antisymm
  · obtain ⟨hm, h⟩ := mem k
    exact Nat.sInf_le (s := S (k+1)) ⟨Nat.mul_pos hp.pos hm,
      (scaled _ hm ((dvd_pow_self p (by omega : k ≠ 0)).trans h)).mpr h⟩
  · obtain ⟨hm, h⟩ := mem (k+1)
    obtain ⟨u, hu⟩ := descend _ hm h
    rw [hu] at hm h ⊢
    have up : 0 < u := Nat.pos_of_ne_zero (by intro he; simp [he] at hm)
    have hb : p ∣ 2 ^ u - 1 := by
      have h' := (dvd_pow_self p (by omega : k+1 ≠ 0)).trans h
      rw [modiff, pow_mul] at h'
      have ferm : (2 : ℕ) ^ p ≡ 2 [MOD p] := by
        have he := (Nat.ModEq.pow_card_sub_one_eq_one hp cop).mul_right 2
        rw [← pow_succ, Nat.sub_add_cancel hp.pos, one_mul] at he
        exact he
      exact (modiff _ _).mpr (h'.trans (ferm.pow u))
    exact Nat.mul_le_mul_left p (Nat.sInf_le (s := S k) ⟨up, (scaled _ up hb).mp h⟩)

end Ghneim374788

theorem OMA.solution : OMA.R_mo_374788_R2_H2_R1.H1 := by
  intro p k hle hp h2 _ hk
  exact Ghneim374788.growth hp h2 (by omega)
    (Ghneim374788.checkSmall ⟨p, by omega⟩ hp.two_le)

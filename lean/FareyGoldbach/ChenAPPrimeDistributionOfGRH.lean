import FareyGoldbach.ChenAPPrimeReduction
import FareyGoldbach.PrimeNumberTheoremUnconditional

/-! # Prime distribution in the AP Chen sieve under Dirichlet GRH -/

open Filter Finset
open scoped Topology Classical

namespace FareyGoldbach

private theorem ap_level_product {δ θ : ℝ} {N r : ℕ} (hN : 0<N) (hr : (r:ℝ)≤(N:ℝ)^δ) :
    r*chenPowerLevel θ N≤chenPowerLevel (δ+θ) N := by
  have hp : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  apply Nat.le_floor
  rw [Nat.cast_mul,Real.rpow_add hp]
  exact mul_le_mul hr (Nat.floor_le (Real.rpow_nonneg hp.le _)) (Nat.cast_nonneg _)
    (Real.rpow_nonneg hp.le _)

private theorem ap_prime_mass {N r b : ℕ} {E ε : ℝ} (hr : 0<r) (hl : 1≤Real.log (N:ℝ))
    (hN : 0<N) (hε : 0<ε)
    (hcard : |((chenAPA N r b).card:ℝ)-(N.primeCounting:ℝ)/r.totient|≤E)
    (he : E≤(ε/2)*chenAPLogScale N r)
    (hpi : |(N.primeCounting:ℝ)/((N:ℝ)/Real.log N)-1|≤ε/2) :
    |((chenAPA N r b).card:ℝ)/chenAPMassScale N r-1|≤ε := by
  let P := (N.primeCounting:ℝ)/r.totient
  let M := chenAPMassScale N r
  have hφ : 0<(r.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hl₀ := zero_lt_one.trans_le hl
  have hm : 0<M := div_pos hn (mul_pos hφ hl₀)
  have hscale : chenAPLogScale N r ≤ M := by
    apply div_le_div_of_nonneg_left hn.le (mul_pos hφ hl₀)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hl,sq_nonneg (Real.log (N:ℝ)-1)]) hφ.le
  have hle : |((chenAPA N r b).card:ℝ)/M-P/M|≤ε/2 := by
    rw [←sub_div,abs_div,abs_of_pos hm]
    exact (div_le_iff₀ hm).mpr (hcard.trans (he.trans (mul_le_mul_of_nonneg_left hscale (by positivity))))
  have heq : P/M=(N.primeCounting:ℝ)/((N:ℝ)/Real.log N) := by
    dsimp only [P,M,chenAPMassScale]
    field_simp
  exact (abs_sub_le _ (P/M) 1).trans (by rw [heq] at hle ⊢; linarith only [hpi,hle])

theorem chenAPPrimeDistribution_of_dirichletGRH {δ θ : ℝ} (hδ : 0<δ)
    (hθ : 11/24<θ) (hsum : δ+θ<1/2) (hGRH : DirichletGRH) :
    ChenAPPrimeDistributionAt δ θ := by
  obtain ⟨C,hC,hAP⟩ := primeAP_count_of_dirichletGRH hGRH
  intro ε hε
  have hh : 0<ε/2 := by positivity
  have hc : 0≤2*C+2 := by linarith
  have hpnt := Metric.tendsto_nhds.mp primeCounting_ratio_unconditional (ε/2) hh
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [chenPowerLevel_allErrors_small hsum hc hh,hpnt,hlog,
    eventually_ge_atTop (2:ℕ)] with N hbudget hpi hL hN _ r b₁ b₂ hr hrδ hb₁ hb₂ hadm
  change 1≤Real.log (N:ℝ) at hL
  have hn : 0<N := by omega
  have hNr : (2:ℝ)≤N := Nat.cast_le.mpr hN
  have hp : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  let D := chenPowerLevel θ N
  let D' := chenPowerLevel (δ+θ) N
  let F := Real.sqrt (N:ℝ)*Real.log (2*(N:ℝ))^2
  let E := (2*C+2)*F
  have hθ₀ : 0≤θ := by linarith only [hθ]
  have hD : 1≤D := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow (by linarith only [hNr] : (1:ℝ)≤N) hθ₀)
  have hRD : r*D≤D' := ap_level_product hn hrδ
  have hD'N : D'≤N := chenPowerLevel_le_self (by linarith only [hsum]) hn
  have hrN : r≤N := (Nat.le_mul_of_pos_right _ hD).trans (hRD.trans hD'N)
  have hF : 1≤F := by
    have hlog₂ : Real.log (N:ℝ)≤Real.log (2*(N:ℝ)) :=
      Real.log_le_log hp (by linarith only [hp])
    apply one_le_mul_of_one_le_of_one_le
    · rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hNr])
    · exact one_le_pow₀ (hL.trans hlog₂)
  have hF₀ := zero_le_one.trans hF
  have hE : 1≤E := one_le_mul_of_one_le_of_one_le (by linarith only [hC]) hF
  have hE₀ := zero_le_one.trans hE
  have hEC : C*F≤E :=
    mul_le_mul_of_nonneg_right (by linarith only [hC] : C≤2*C+2) hF₀
  have hphysical (k : ℕ) (hk : 0<k) (hkD : k≤N) (u : ℕ) (hu : u.Coprime k) :
      |((N.primesLE.filter (fun p => p%k=u%k)).card:ℝ)-(N.primeCounting:ℝ)/k.totient|≤C*F := by
    simpa only [F,mul_assoc] using hAP hN hk hkD hu
  have hpoint (d : ℕ) (hd : 0<d) (hdD : d≤D) (hcD : d.Coprime (r*N)) :
      |chenAPPrimeError N r b₁ d|≤E := by
    apply (chenAPPrimeError_le_of_prime_classes (E:=C*F) hr hd hb₁ hcD ?_).trans
    · dsimp only [E]
      nlinarith only [hF₀]
    · intro e u he heD hu
      exact hphysical e he (heD.trans ((Nat.mul_le_mul_left r hdD).trans (hRD.trans hD'N))) u hu
  obtain ⟨hred,hmed⟩ := chenAPPrimeDistribution_finite hN hb₂ hadm hE hpoint
  have hφ : 0<(r.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have hφD : (r.totient:ℝ)*(D:ℝ)≤(D':ℝ) :=
    by exact_mod_cast (Nat.mul_le_mul_right D (Nat.totient_le r)).trans hRD
  have hfac : 1≤1+Real.log (N:ℝ) := by linarith only [hL]
  have htotal : (D:ℝ)*E*(1+Real.log N)≤(ε/2)*chenAPLogScale N r := by
    have hb : (D':ℝ)*E*(1+Real.log N)≤(ε/2)*chenLogScale N := by
      simpa only [D',E,F,mul_assoc] using hbudget
    have hscale : (ε/2)*chenAPLogScale N r=((ε/2)*chenLogScale N)/(r.totient:ℝ) := by
      unfold chenAPLogScale chenLogScale
      ring
    rw [hscale]
    apply (le_div_iff₀ hφ).mpr
    calc _ = ((r.totient:ℝ)*D)*E*(1+Real.log N) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hφD hE₀) (zero_le_one.trans hfac)).trans hb
  have hplain := (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg D) hE₀) hfac).trans htotal
  have hone : E≤(ε/2)*chenAPLogScale N r :=
    (le_mul_of_one_le_left hE₀ (Nat.one_le_cast.mpr hD)).trans hplain
  have hs : 0≤chenAPLogScale N r := by unfold chenAPLogScale; positivity
  have hmain := hphysical r hr hrN b₁ hb₁
  rw [←chenAPA_card_eq_prime_class] at hmain
  refine ⟨ap_prime_mass hr hL hn hε (hmain.trans hEC) hone ?_,
    hred.trans (hplain.trans (mul_le_mul_of_nonneg_right (by linarith only [hε]) hs)),
    hmed.trans (htotal.trans (mul_le_mul_of_nonneg_right (by linarith only [hε]) hs))⟩
  simpa only [Real.dist_eq] using hpi.le

end FareyGoldbach

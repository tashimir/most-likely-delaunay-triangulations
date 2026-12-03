-- Supports "Cycle agreement and decoding a maximum independent set" in the paper.
import MostLikelyDelaunay.BlockFactors

namespace MostLikelyDelaunay.BlockSmallness

structure Budget (D E Kp Rb H c m A w : ℝ) : Prop where
  cycle : 12*D*m*A ≤ 1/4
  product : E*m*A ≤ 1/16
  size : m*A ≤ 1
  mixed : ∀ {n : ℝ}, 0 ≤ n → n ≤ m →
    9/4*((12*D*n*A)^2*Real.exp (12*D*n*A))+2*(Rb*m^2*A*w) ≤ c*A/4
  constant : ∀ {W : ℝ}, 4*c^2*w ≤ W → 2*(Kp+Rb)*m^2*A*w ≤ 2/5*W
  cap : ∀ {e B C : ℝ}, 0 ≤ e → e ≤ m → B ≤ H*w → C ≤ H*w →
    e*(B+C)+Rb*m^2*A*w ≤ 7/8

theorem exists_budget {D E Kp Rb H c : ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ Kp) (hR : 0 ≤ Rb) (hH : 0 ≤ H) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ {m A w : ℝ}, 1 ≤ m → 0 ≤ w → w ≤ A → A ≤ 1 →
      m^2*A ≤ η → Budget D E Kp Rb H c m A w := by
  let u := min 1 (min c (c^2))
  let K := 1+48*D+16*E+4*(27/8*(12*D)^2+2*Rb)+2*(Kp+Rb)+8*(2*H+Rb)
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hu : 0 < u := lt_min zero_lt_one (lt_min hc (by positivity))
  have u₁ : u ≤ 1 := min_le_left ..
  have uc : u ≤ c := (min_le_right ..).trans (min_le_left ..)
  have us : u ≤ c^2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨u/K, div_pos hu hKpos, ?_⟩
  intro m A w hm hw hwA hA1 hη
  let x := m^2*A
  have hA := hw.trans hwA
  have hm0 := zero_le_one.trans hm
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have scaled {b : ℝ} (hb : b ≤ K) : b*x ≤ u :=
    (mul_le_mul_of_nonneg_right hb hx).trans (by
      change K*(m^2*A) ≤ u
      simpa only [mul_comm K (m^2*A)] using (le_div_iff₀ hKpos).1 hη)
  have hmA : m*A ≤ x :=
    mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right hm hm0] : m ≤ m^2) hA
  have x1 : x ≤ 1 := by
    have := (scaled (b := 1) (by dsimp [K]; nlinarith only [hD,hE,hK,hR,hH,sq_nonneg (12*D)])).trans u₁
    simpa using this
  have capD := (scaled (b := 48*D) (by dsimp [K]; nlinarith only [hD,hE,hR,hK,hH,sq_nonneg (12*D)])).trans u₁
  have capE := (scaled (b := 16*E) (by dsimp [K]; nlinarith only [hD,hE,hR,hK,hH,sq_nonneg (12*D)])).trans u₁
  have cy : 12*D*m*A ≤ 1/4 := by
    nlinarith only [capD, mul_le_mul_of_nonneg_left hmA hD]
  refine ⟨cy, ?_, hmA.trans x1, ?_, ?_, ?_⟩
  · nlinarith only [capE, mul_le_mul_of_nonneg_left hmA hE]
  · intro n hn hnm
    let X := 12*D*n*A
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hXm : X ≤ 12*D*m*A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnm (by positivity)) hA
    have hXsm := hXm.trans cy
    have he := BlockFactors.exp_error hX (by linarith)
    have hs : X^2 ≤ (12*D)^2*x*A := by
      have sq := pow_le_pow_left₀ hX hXm 2
      dsimp only [x]
      nlinarith only [sq]
    have herr : X^2*Real.exp X ≤ (12*D)^2*x*A*(3/2) :=
      mul_le_mul hs (by linarith only [he,hXsm]) (Real.exp_pos _).le (by positivity)
    have one := (scaled (b := 4*(27/8*(12*D)^2+2*Rb))
      (by dsimp [K]; linarith only [hD,hE,hK,hH,hR])).trans uc
    have num := mul_le_mul_of_nonneg_right one hA
    have wr := mul_le_mul_of_nonneg_left hwA (show 0 ≤ Rb*x by positivity)
    change 9/4*(X^2*Real.exp X)+2*(Rb*m^2*A*w) ≤ c*A/4
    dsimp [x] at herr num wr
    nlinarith only [herr,num,wr]
  · intro W hW
    have one := (scaled (b := 2*(Kp+Rb)) (by dsimp [K]; nlinarith only [hD,hE,hK,hR,hH,sq_nonneg (12*D)])).trans us
    have num := mul_le_mul_of_nonneg_right one hw
    dsimp [x] at num
    nlinarith only [hW,num,mul_nonneg (sq_nonneg c) hw]
  · intro e B C he hem hB hC
    have ec := mul_le_mul_of_nonneg_left (add_le_add hB hC) he
    have cap := (scaled (b := 8*(2*H+Rb)) (by dsimp [K]; nlinarith only [hD,hE,hK,hR,hH,sq_nonneg (12*D)])).trans u₁
    have cmp := mul_le_mul hem hwA hw hm0
    have cost := mul_le_mul_of_nonneg_left (cmp.trans hmA) hH
    have rest := mul_le_mul_of_nonneg_left (hwA.trans hA1) (show 0 ≤ Rb*x by positivity)
    dsimp only [x] at cost rest cap
    nlinarith only [ec,cost,rest,cap]

theorem bridge_field_budget {G J C c c₁ A w B D lam : ℝ}
    (hJ : 0 < J) (hJG : J ≤ G) (hC : 0 < C) (hA : 0 ≤ A)
    (hw : 0 ≤ w) (hscale : w ≤ c₁*A) (hc₁ : c₁ ≤ c*J/(250*G*C^2))
    (hB : B ≤ 4*C^2*w) (hD : D ≤ 4*C^2*w) (hlam : |lam| ≤ 6*C^2/J*w) :
    6*max B D + 27/4*G*|lam| ≤ c*A/2 := by
  have hG := hJ.trans_le hJG
  have wc := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < 250*G*C^2)).1 hc₁) hA
  have bound := (max_le hB hD)
  have hscale' := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 250*G*C^2 by positivity)
  have field : J*|lam| ≤ 6*C^2*w := by
    have hh := mul_le_mul_of_nonneg_left hlam hJ.le
    calc
      _ ≤ J*(6*C^2/J*w) := hh
      _ = _ := by field_simp
  have f := mul_le_mul_of_nonneg_left field hG.le
  have b := mul_le_mul_of_nonneg_left bound hJ.le
  have jg := mul_le_mul_of_nonneg_right hJG (show 0 ≤ C^2*w by positivity)
  apply (mul_le_mul_iff_right₀ hJ).1
  nlinarith only [b,f,jg,wc,hscale',mul_nonneg (mul_nonneg hG.le (sq_nonneg C)) hw]

end MostLikelyDelaunay.BlockSmallness

import Unified.DotTakeover.Zoom.Final
import Unified.DotTakeover.Zoom.Interior

noncomputable section
open MeasureTheory Set Filter Unified
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open Unified.Local17.Physical (FM powerIndex focus full Law)
open Unified.Local17.Zoom
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom
universe v

def Entry (Q : Law) (k b L ε r : ℝ) : Prop :=
  ∀ ν ∈ Local18.box (2*L), 8*b^r ≤ (full Q k b ν).real (inside L ε)

/-- Ordinary regularized return at ratio b, in the original filtration
    after an arbitrary deterministic cut. This interface is discharged
    separately using the ambient return law and the strong reader. -/
def BoxAt (Q : Law) (α γ r : ℝ) : Prop :=
  let k := powerIndex α γ
  ∀ b L ε : ℝ, b ∈ Ioo (0:ℝ) 1 → 0 < L → 0 < ε → Entry Q k b L ε r →
    ∃ ξ R₀ : ℝ, 0 < ξ ∧ 0 < R₀ ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {d : ClockRoot.Driver P F α} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
      (B : Fixed α), B.ξ ≤ ξ → Icc (-R₀) R₀ ⊆ B.A →
      SchemePath d B.scheme γ μ X u → ∀ R : ℝ≥0,
      ∀ᵐ z ∂P.restrict {z | X R z ∈ Local18.box L},
        4*b^r ≤ (P[flag {z | focus b k 0 (X (R+(1-b).toNNReal) z) ∈ Local18.box L} | F R]) z

def level {Ω : Type*} (X : Paths.Process Ω) (b k L t x : ℝ) (i : ℕ) : Set Ω :=
  {z | focus (b^i) k x (X ((t-b^i).toNNReal) z) ∈ Local18.box L}

theorem zoom_time {b t : ℝ} (hb : 0 < b) (hb' : b < 1) (ht : 1 ≤ t) (i : ℕ) :
    (b^i).toNNReal * (((t-b^i)/b^i).toNNReal+(1-b).toNNReal) = (t-b^(i+1)).toNNReal := by
  have hp := pow_pos hb i
  have hl : 0 ≤ t-b^i := sub_nonneg.mpr ((pow_le_one₀ hb.le hb'.le).trans ht)
  have h : 0 ≤ t-b^(i+1) := sub_nonneg.mpr ((pow_le_one₀ hb.le hb'.le).trans ht)
  apply NNReal.eq
  rw [NNReal.coe_mul,NNReal.coe_add,Real.coe_toNNReal _ hp.le,Real.coe_toNNReal _
    (div_nonneg hl hp.le),Real.coe_toNNReal _ (sub_nonneg.mpr hb'.le),Real.coe_toNNReal _ h,
    mul_add,mul_div_cancel₀ _ hp.ne',pow_succ]
  ring

theorem level_return {Q : Law} {α γ b r L ε : ℝ}
    (ha : RootAux.Admissible α γ) (hb : 0 < b) (hb' : b < 1)
    (hl : 0 < L) (he : 0 < ε) (power : Entry Q (powerIndex α γ) b L ε r)
    (boxAt : BoxAt.{v} Q α γ r) (N : ℕ) :
    let k := powerIndex α γ
    ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {d : ClockRoot.Driver P F α} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
      (B : Fixed α), B.ξ ≤ ξ → Icc (-R) R ⊆ B.A →
      SchemePath d B.scheme γ μ X u → ∀ t x : ℝ, 1 ≤ t → |x| ≤ 1 → ∀ i < N,
      ∀ᵐ z ∂P.restrict (level X b k L t x i),
        4*b^r ≤ (P[flag (level X b k L t x (i+1)) | F ((t-b^i).toNNReal)]) z := by
  intro k
  obtain ⟨ξ,R,hξ,hR,ret⟩ := boxAt b L ε ⟨hb,hb'⟩ hl he power
  refine ⟨(b^N)^k*ξ,1+R,by positivity,by positivity,?_⟩
  intro Ω m P inst F fr fc d μ X u B small wide sol t x ht hx i hi
  let T := (b^i).toNNReal
  let a := t-b^i
  let cut := (a/b^i).toNNReal
  have hp := pow_pos hb i
  have hT : 0 < T := Real.toNNReal_pos.mpr hp
  have et : (T:ℝ) = b^i := Real.coe_toNNReal _ hp.le
  have ht1 : (T:ℝ) ≤ 1 := et.trans_le (pow_le_one₀ hb.le hb'.le)
  have ha0 : 0 ≤ a := sub_nonneg.mpr ((pow_le_one₀ hb.le hb'.le).trans ht)
  have hk : 0 ≤ k := by
    have hα := zero_lt_one.trans ha.lower
    have hd : 0 < α-α*γ := by nlinarith [ha.sub]
    exact div_nonneg (by linarith [ha.upper]) (by positivity : 0 ≤ 2*(α-α*γ))
  have hs : B.ξ ≤ (T:ℝ)^k*ξ := small.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity)
      ((pow_le_pow_of_le_one hb.le hb'.le hi.le).trans_eq et.symm) hk) hξ.le)
  obtain ⟨sx,sa⟩ := parameters B hT ht1 hx hR hs wide
  obtain ⟨d',scaledSol⟩ := scheme_scaled hT x B sol
  have low := ret (d:=d') (scaled hT k x B) sx sa scaledSol cut
  have eqT : T*cut = (t-b^i).toNNReal := time_start hp ha0
  have eqE : T*(cut+(1-b).toNNReal) = (t-b^(i+1)).toNNReal := zoom_time hb hb' ht i
  have eq₁ : {z | process T k x X cut z ∈ Local18.box L} = level X b k L t x i := by
    simp only [process,eqT,et,level]
  have eq₂ : {z | focus b k 0 (process T k x X (cut+(1-b).toNNReal) z) ∈ Local18.box L} =
      level X b k L t x (i+1) := by
    simp only [process,eqE,et,focus_center hb hp,pow_succ,level]
  have eqF : changed F hT cut = F ((t-b^i).toNNReal) := congrArg F eqT
  rw [eq₁,eq₂,eqF] at low
  exact low

theorem choose_K {b c M : ℝ} (hb : 0 < b) (hb' : b < 1) (hc : 0 < c)
    (hm : 0 < M) {q : ℝ} (hq : 0 < q) (r : ℝ) :
    ∃ K : ℝ, 0 < K ∧ M/K^q/(1-b^(c/2)) = b^r := by
  have hp := sub_pos.mpr (Real.rpow_lt_one hb.le hb' (half_pos hc))
  let a := M/((1-b^(c/2))*b^r)
  have a0 : 0 < a := by unfold a; positivity
  refine ⟨a^(1/q),by positivity,?_⟩
  rw [← Real.rpow_mul a0.le,one_div,inv_mul_cancel₀ hq.ne',Real.rpow_one]
  unfold a
  field_simp

theorem one_charge {b c q K M δ : ℝ} (hb : 0 < b) (hc : 0 < c) (hq : 0 < q)
    (hk : 0 < K) (hm : 0 < M) (m : ℕ) (hd : 0 < δ) (hle : δ ≤ b^m) :
    M*δ^c/(K*(b^(c/(2*q)))^m)^q ≤ M/K^q*(b^(c/2))^m := by
  let u := b^(c/2)
  have hu : 0 < u := Real.rpow_pos_of_pos hb _
  have θ : ((b^(c/(2*q)))^m)^q = u^m := by
    rw [pow_exchange _ (by positivity),← Real.rpow_mul hb.le,
      show c/(2*q)*q = c/2 by field_simp]
  have h : (b^m)^c = u^m*u^m := by
    rw [pow_exchange _ hb.le,← mul_pow]
    unfold u
    rw [← Real.rpow_add hb,add_halves]
  rw [Real.mul_rpow hk.le (by positivity),θ]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hle hc.le) hm.le) (by positivity))
  rw [h]
  change M*(u^m*u^m)/(K^q*u^m) ≤ M/K^q*u^m
  exact le_of_eq (by field_simp)

theorem paper_threshold {b : ℝ} (hb : 0 < b) (c q K : ℝ) (i n : ℕ) :
    K * (b^(c/(2*q)))^(i-n) = K * b^(c*((i-n:ℕ):ℝ)/(2*q)) := by
  rw [← Real.rpow_mul_natCast hb.le]
  congr 2
  ring

def failures {Ω : Type*} (X : Paths.Process Ω) (b k K θ t x : ℝ) (i : ℕ) : Set Ω :=
  {z | ∃ n ≤ i, z ∈ miss X (b^n) k t x (t-b^i) (t-b^(i+1)) (K*θ^(i-n))}

theorem ancestors {α γ j q M b K : ℝ} (short : ShortAt.{v} α γ j q M)
    (hm : 0 < M) (hq : 0 < q) (hc : 0 < c₀ α j q)
    (hb : 0 < b) (hb' : b < 1) (hk : 0 < K)
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {d : ClockRoot.Driver P F α} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (B : Fixed α) (h : SchemePath d B.scheme γ μ X u) {t : ℝ} (ht : 1 ≤ t) (x : ℝ) (i : ℕ) :
    let k := powerIndex α γ
    let c := c₀ α j q
    let θ := b^(c/(2*q))
    MeasurableSet[F ((t-b^(i+1)).toNNReal)] (failures X b k K θ t x i) ∧
    Cost P (F ((t-b^i).toNNReal)) (failures X b k K θ t x i) (M/K^q/(1-b^(c/2))) := by
  intro k c θ
  let a := t-b^i
  let e := t-b^(i+1)
  let E (n : ℕ) := miss X (b^n) k t x a e (K*θ^(i-n))
  have ha : 0 ≤ a := sub_nonneg.mpr ((pow_le_one₀ hb.le hb'.le).trans ht)
  have he : a < e := by
    have hlt : b^(i+1) < b^i := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hb i) hb'
    exact sub_lt_sub_left hlt _
  have het : e ≤ t := sub_le_self _ (pow_pos hb _).le
  constructor
  · have eq : failures X b k K θ t x i = ⋃ n : ℕ, ⋃ (_ : n ≤ i), E n := by
      ext z
      simp only [failures,mem_ofPred_eq,mem_iUnion,exists_prop,E,a,e]
    rw [eq]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      miss_meas h (pow_pos hb n) ha he het k x _
  refine geometric_cost (Real.rpow_nonneg hb.le _) (Real.rpow_lt_one hb.le hb' (half_pos hc))
    (by positivity : 0 ≤ M/K^q) E i ?_
  intro n hn
  have len : t-a ≤ b^n := by
    rw [show t-a = b^i from sub_sub_cancel _ _]
    exact pow_le_pow_of_le_one hb.le hb'.le hn
  have hp := pow_pos hb n
  have upper : (e-a)/b^n ≤ b^(i-n) := by
    rw [← ancestor_ratio hb hn]
    exact div_le_div_of_nonneg_right (by unfold e a; linarith [pow_pos hb (i+1)]) hp.le
  have pt : 0 < θ := Real.rpow_pos_of_pos hb _
  have row := clock_cost short hq h hp ha he het len (mul_pos hk (pow_pos pt (i-n))) x
  exact row.mono (fun _ h => h)
    (one_charge hb hc hq hk hm _ (div_pos (sub_pos.mpr he) hp) upper)

end Unified.DotTakeover.Zoom

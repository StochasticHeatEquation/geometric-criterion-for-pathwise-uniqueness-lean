import Unified.DotTakeover.OrdinaryWindowPower

noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowPower
open TruncatedSpectral
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

theorem scale_factor {H R s τ k : ℝ} (hH : 0 < H) (hR : 1 ≤ R) (hs : 0 < s) :
    (s / shortLag H R)^τ * R^(k/2) = 256^τ * (s/H)^τ * R^(2*τ+k/2) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have he : s / shortLag H R = (256*(s/H))*R^2 := by
    unfold shortLag
    field_simp
  rw [he,Real.mul_rpow (by positivity : 0 ≤ 256*(s/H)) (sq_nonneg R),
    Real.mul_rpow (by norm_num : 0 ≤ (256:ℝ)) (by positivity : 0 ≤ s/H),
    ← Real.rpow_natCast,← Real.rpow_mul hRp.le,show ((2:ℕ):ℝ) * τ = 2*τ by norm_num]
  rw [mul_assoc (256^τ * (s/H)^τ),← Real.rpow_add hRp]

theorem truncated_power_window {a γ ρ τ A D d c C : ℝ}
    (ha : RootAux.Admissible a γ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hd : 0 < d)
    (hc : 0 < c) (hC : c ≤ C) (hτ : 0 < τ) (hτρ : τ ≤ ρ) :
    let k := SHEClosed.Joint.scaling a γ
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 inferInstance} [F.IsComplete P] [F.IsRightContinuous]
      {dr : ClockRoot.Driver P F a} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM},
      SchemePath dr .power γ μ X u →
      HalfDrop P X μ k γ D d → RestartWeight P X k ρ A →
      ∀ (H R s x : ℝ), 0 < s → s ≤ H → 1 ≤ R →
      (∀ᵐ y ∂μ.toMeasure, y ∈ Icc (x-R*Real.sqrt H) (x+R*Real.sqrt H)) →
      P.real {w | obs s k x (X (H-s).toNNReal w) ∈ Icc c C} ≤
        K*(s/H)^τ*R^(2*τ+k/2) := by
  intro k
  have hk : 0 ≤ k := scalingPositive ha.lower ha.upper ha.sub
  obtain ⟨B,hB,weightBound⟩ := truncated_start_spectral_weight ha hD hd
  let z := (c/Real.sqrt 128)^(1/4:ℝ)*(1+C)^(-8:ℝ)
  have hCp := hc.trans_le hC
  have hz : 0 < z := by dsimp [z]; positivity
  let M := max 1 (A*B/z)
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨M*256^τ,mul_nonneg (zero_le_one.trans hM) (by positivity),?_⟩
  intro Ω m P inst F fc fr dr X u μ sol bridge restart H R s x hs hHs hR supp
  have hH := hs.trans_le hHs
  let t := shortLag H R
  have ht : 0 < t := short_pos hH hR
  have htH : t < H := short_le hH hR
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hfactor : (M*256^τ)*(s/H)^τ*R^(2*τ+k/2) = M*((s/t)^τ*R^(k/2)) := by
    rw [scale_factor hH hR hs]
    ring
  rw [hfactor]
  by_cases hst : s ≤ t
  · obtain ⟨is,bs⟩ := restart H s t x hs hst htH.le
    have hT : (((H-t).toNNReal : ℝ≥0):ℝ) = H-t := Real.coe_toNNReal _ (sub_nonneg.mpr htH.le)
    obtain ⟨it,bt⟩ := weightBound P sol bridge H R x hH hR supp (H-t).toNNReal hT
    change (∫ w, weight t k x (X (H-t).toNNReal w) ∂P) ≤ B*R^(k/2) at bt
    have hl : s/t ≤ 1 := (div_le_one ht).mpr hst
    have hp : (s/t)^ρ ≤ (s/t)^τ := Real.rpow_le_rpow_of_exponent_ge (by positivity) hl hτρ
    have hi := probability_from_weight (P:=P) (k:=k) hs hc hC
      (((Strong.path_equation sol).2.1.adapted _).mono (F.le _) le_rfl) x is
    change _ ≤ _ / z at hi
    have hbs := (bs.trans (mul_le_mul_of_nonneg_left bt (mul_nonneg hA (Real.rpow_nonneg (by positivity) _))))
    calc
      _ ≤ (∫ w, weight s k x (X (H-s).toNNReal w) ∂P) / z := hi
      _ ≤ A*(s/t)^ρ*(B*R^(k/2))/z := div_le_div_of_nonneg_right hbs hz.le
      _ = (A*B/z)*((s/t)^ρ*R^(k/2)) := by ring
      _ ≤ M*((s/t)^τ*R^(k/2)) := mul_le_mul (le_max_right _ _)
        (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hRp.le _)) (by positivity) (zero_le_one.trans hM)
  · have hl : 1 ≤ s/t := (le_div_iff₀ ht).mpr (by simpa using (le_of_not_ge hst))
    have hx : 1 ≤ (s/t)^τ := Real.one_le_rpow hl hτ.le
    have hy : 1 ≤ R^(k/2) := Real.one_le_rpow hR (by linarith)
    calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ M*((s/t)^τ*R^(k/2)) := by
        simpa only [one_mul] using mul_le_mul hM (show 1 ≤ (s/t)^τ*R^(k/2) by nlinarith only [hx,hy,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)])
          (show 0 ≤ (1:ℝ) by norm_num) (zero_le_one.trans hM)

end Unified.DotTakeover.OrdinaryWindowPower
#print axioms Unified.DotTakeover.OrdinaryWindowPower.scale_factor
#print axioms Unified.DotTakeover.OrdinaryWindowPower.truncated_power_window

import Unified.Local17.ShortAgreement
import Unified.TailInterface

/-! Shared scalar and output-space clocks for both noises.
The intensity is signed. All time windows exclude the left endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Conv Unified.Local17.Short Unified.Stable
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SHEUnified.Group11.Pair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {a q γ : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
    {G : Set Ω}

def C (T : ℝ≥0) : ℝ := (atom_bdd T).choose

theorem atom_le (T s : ℝ≥0) (y : ℝ) : ‖atom T s y‖ ≤ C T :=
  (atom_bdd T).choose_spec s y

theorem C_nonneg (T : ℝ≥0) : 0 ≤ C T := (norm_nonneg _).trans (atom_le T 0 0)

def heat (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  H s ω y • atom T s y

private theorem signed_pred_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : Tail.Pred F H) (f : ℝ≥0 × ℝ → E) (hf : Measurable f) :
    Tail.Pred F (fun s ω y => H s ω y • f (s,y)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => z.1.1) :=
    (Picard.predictable_time (F:=F)).comp measurable_fst
  have hh : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => H z.1.1 z.1.2 z.2) := p
  exact hh.smul (hf.comp (ht.prodMk measurable_snd))

set_option maxHeartbeats 2400000 in
theorem heat_pred (p : Tail.Pred F H) (T : ℝ≥0) : Tail.Pred F (heat T H) :=
  signed_pred_smul p _ (measurable_atom T)

omit m in
theorem heat_clock (ha : 0 < a) (H : ℝ≥0 → Ω → ℝ → ℝ) (r T : ℝ≥0) (ω : Ω) :
    Tail.clock a r T (heat T H) ω ≤
      (ENNReal.ofReal (C T))^a * Tail.clock a r T H ω := by
  have h := ENNReal.rpow_ne_top_of_nonneg ha.le (ENNReal.ofReal_ne_top (r:=C T))
  unfold Tail.clock
  rw [← lintegral_const_mul' _ _ h]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ h]
  apply lintegral_mono
  intro y
  dsimp only
  rw [← ENNReal.mul_rpow_of_nonneg _ _ ha.le]
  apply ENNReal.rpow_le_rpow _ ha.le
  rw [heat,← ofReal_norm,← ofReal_norm,norm_smul,mul_comm ‖H _ _ _‖,
    ← ENNReal.ofReal_mul (C_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (atom_le ..) (norm_nonneg _))

theorem heat_fin (ha : 0 < a) (h : ∀ᵐ ω ∂P, Tail.clock a r T H ω ≠ ∞) :
    ∀ᵐ ω ∂P, Tail.clock a r T (heat T H) ω ≠ ∞ := by
  filter_upwards [h] with ω hw
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha.le ENNReal.ofReal_ne_top) hw)
    (heat_clock ha H r T ω)

omit m in
theorem exhaust_time (ha : 0 < a) {w : Ω} (hf : Tail.clock a r T H w ≠ ∞) :
    ∀ᶠ n : ℕ in atTop, cap a r T H n w = T := by
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hf
  filter_upwards [eventually_ge_atTop k] with n hn
  have hh : (T : WithTop ℝ≥0) ≤ energyStop (control a r T H) n w := by
    by_contra! he
    obtain ⟨t,ht,he'⟩ := (energyStop_lt_iff (H:=control a r T H) n w T).mp he
    have hb := he'.trans_le (pathEnergy_mono _ w ht.le)
    change (n:ℝ≥0∞) < pathEnergy (control a r T H) T w at hb
    rw [energy_eq ha,min_self] at hb
    exact hb.not_ge (hk.le.trans (Nat.cast_le.mpr hn))
  exact WithTop.coe_injective (by rw [cap_coe,min_eq_right hh])

theorem stop_pred [F.IsRightContinuous] (p : Tail.Pred F H)
    (a : ℝ) (r T : ℝ≥0) (n : ℕ) : Tail.Pred F (stopped a r T H n) :=
  PredictableField.stopField (show PredictableField F H from p) (cap_stop p a r T n)

theorem stop_fin (P : Measure Ω) (ha : 0 < a) (r T : ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, Tail.clock a r T (stopped a r T H n) ω ≠ ∞ :=
  ae_of_all _ fun ω => ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (budget_le ha r T H n ω)

def unitCost (T : ℝ≥0) (a q : ℝ) :=
  ((ENNReal.ofReal (C T))^a)^(q/a)

def noiseCost (T : ℝ≥0) (a q : ℝ) (K : ℝ≥0∞) :=
  (2:ℝ≥0∞)^q * (K + K * unitCost T a q)

theorem noiseCost_ne (T : ℝ≥0) (ha : 0 < a) (hq : 0 < q) {K : ℝ≥0∞} (hK : K ≠ ∞) :
    noiseCost T a q K ≠ ∞ := by
  have ht := div_pos hq ha
  unfold noiseCost unitCost
  finiteness

theorem add_max {U V : Ω → ℝ≥0∞} {K : ℝ≥0∞}
    (ha : 0 < a) (hq : 0 < q) (hu : Measurable U)
    (h1 : (∫⁻ ω in G, U ω ^ q ∂P) ≤ K * ∫⁻ ω in G, Tail.clock a r T H ω ^ (q/a) ∂P)
    (h2 : (∫⁻ ω in G, V ω ^ q ∂P) ≤
      K * ∫⁻ ω in G, Tail.clock a r T (heat T H) ω ^ (q/a) ∂P) :
    (∫⁻ ω in G, (U ω + V ω) ^ q ∂P) ≤
      noiseCost T a q K * ∫⁻ ω in G, Tail.clock a r T H ω ^ (q/a) ∂P := by
  have ht := div_pos hq ha
  have hf : unitCost T a q ≠ ∞ := by unfold unitCost; finiteness
  have he : (∫⁻ ω in G, Tail.clock a r T (heat T H) ω ^ (q/a) ∂P) ≤
      unitCost T a q * ∫⁻ ω in G, Tail.clock a r T H ω ^ (q/a) ∂P := by
    rw [← lintegral_const_mul' _ _ hf]
    apply lintegral_mono
    intro ω
    exact (ENNReal.rpow_le_rpow (heat_clock ha H r T ω) ht.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ ht.le)
  refine (lintegral_mono fun ω => ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
      (U ω) (V ω) hq.le).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top),
    lintegral_add_left (hu.pow_const _),noiseCost,mul_assoc ((2:ℝ≥0∞)^q),add_mul,
    mul_assoc K (unitCost T a q)]
  exact mul_le_mul_right (add_le_add h1 (h2.trans (mul_le_mul_right he _))) _

/-- Prefix equality for scalar paths includes the jump at the cutoff.
Output agreement uses a space-time class, so the final time slice has zero measure. -/
def Tracks (P : Measure Ω) (r T : ℝ≥0) (σ : Ω → ℝ≥0)
    (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space)
    (U : ℝ≥0 → Ω → ℝ) (V : ℝ≥0 → Ω → Conv.Space) : Prop :=
  ∀ᵐ ω ∂P, (∀ t ∈ Icc r (σ ω), J t ω = U t ω) ∧ U r ω = 0 ∧ V r ω = 0 ∧
    ∀ᵐ z ∂strip r (σ ω), M T ω z = V T ω z

def Maximal (P : Measure Ω) (F : Filtration ℝ≥0 m) (a q : ℝ) (r T : ℝ≥0)
    (H : ℝ≥0 → Ω → ℝ → ℝ) (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space)
    (K : ℝ≥0∞) : Prop :=
  ∀ n : ℕ, ∃ (U : ℝ≥0 → Ω → ℝ) (V : ℝ≥0 → Ω → Conv.Space),
    Tracks P r T (cap a r T H n) J M U V ∧
    Measurable (fun ω => Tail.maximum r T U ω + Tail.maximum r T V ω) ∧
    ∀ G : Set Ω, MeasurableSet[F r] G →
      (∫⁻ ω in G, (Tail.maximum r T U ω + Tail.maximum r T V ω)^q ∂P) ≤
        noiseCost T a q K * ∫⁻ ω in G, budget a r T H n ω ^ (q/a) ∂P

end SHEUnified.Group11.Pair

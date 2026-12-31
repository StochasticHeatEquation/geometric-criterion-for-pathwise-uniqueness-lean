import Unified.WeakCutR3.PairBounds
import SourceCenter

/-! Source-moment-proof. S is the extension by zero of the source
on (0,T] x R. For a shifted problem the time origin is the cut and
the initial filtration is the sigma field of its past. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Mild Unified.Gaussian Unified.Conv Unified.Stable
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Source.Moment

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {a γ q : ℝ}
    {S : Kernel Ω Z} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}

def Y (X : Paths.Process Ω) (ω : Ω) (t : ℝ≥0) : ℝ≥0∞ := (X t ω).mass

def d (u : Paths.Field Ω) (ω : Ω) (z : ℝ × ℝ) : ℝ≥0∞ := u z.1.toNNReal ω z.2

def input (S : Kernel Ω Z) (T : ℝ≥0) (ω : Ω) : Conv.Space :=
  ∫ z, atom T z.1 z.2 ∂S ω

theorem input_integrable (T : ℝ≥0) (ν : Measure Z) [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (atom T)) ν :=
  (integrable_const (Pair.C T)).mono' (measurable_atom T).aestronglyMeasurable
    (ae_of_all _ fun z => Pair.atom_le T z.1 z.2)

theorem input_le (S : Kernel Ω Z) (T : ℝ≥0) (ω : Ω) :
    ‖input S T ω‖ₑ ≤ ENNReal.ofReal (Pair.C T) * S ω univ := by
  unfold input
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  rw [← lintegral_const]
  apply lintegral_mono
  intro z
  change ‖atom T z.1 z.2‖ₑ ≤ ENNReal.ofReal (Pair.C T)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Pair.atom_le ..)

/-- Only the mass test and the stated L² identity enter the estimate.
The smooth tests are used separately, after obtaining the root moment. -/
structure Data (P : Measure Ω) (F : Filtration ℝ≥0 m) (a γ q : ℝ) (T : ℝ≥0)
    (S : Kernel Ω Z) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (H : ℝ≥0 → Ω → ℝ → ℝ) (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space) : Prop where
  adapted : Adapted F X
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  pred : Paths.PredictableField F.predictable u
  left : ∀ᵐ p ∂P.prod (volume.restrict (Ioc (0:ℝ) T)),
    FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) p.2.toNNReal) =
      Paths.densityMeasure (u p.2.toNNReal p.1)
  amplitude : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
    ∀ᵐ y ∂volume, |H s.toNNReal ω y| ≤ (u s.toNNReal ω y : ℝ)^γ
  coeff : Tail.Pred F H
  clock : ∀ᵐ ω ∂P, Tail.clock a 0 T H ω ≠ ∞
  finite : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω)
  moment : (∫⁻ ω, S ω univ ^ q ∂P) < ∞
  mass : ∀ t ≤ T, ∀ᵐ ω ∂P,
    ((X t ω).mass : ℝ) = J t ω + (S ω).real (Prod.fst ⁻¹' Ioc 0 t)
  mild : ∀ᵐ ω ∂P, ∀ᵐ z ∂Local17.Short.strip 0 T,
    (u z.1.toNNReal ω z.2 : ℝ) = (M T ω + input S T ω : Conv.Space) z

theorem Data.shape (h : Data P F a γ q T S X u H J M) (hg : 0 ≤ γ) :
    ∀ᵐ ω ∂P, Pair.Shape γ 0 T H (Y X) (d u) ω := by
  filter_upwards [h.cadlag,Measure.ae_ae_of_ae_prod h.left,h.amplitude] with ω hc hl ha
  have hu : Measurable (d u ω) := by
    have hm := Measurable.mono h.pred
      (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
    have hv : Measurable (fun z : ℝ × ℝ => u z.1.toNNReal ω z.2) :=
      hm.comp (((measurable_real_toNNReal.comp measurable_fst).prodMk
        measurable_const).prodMk measurable_snd)
    exact hv.coe_nnreal_ennreal
  refine ⟨hu,?_⟩
  filter_upwards [hl,ha,ae_restrict_of_ae (Mild.current_eq_left hc)] with s hs hb he
  constructor
  · have hμ : (X s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (u s.toNNReal ω) :=
      (congrArg FiniteMeasure.toMeasure he).trans hs
    rw [Y,FiniteMeasure.ennreal_mass,hμ,Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact le_rfl
  filter_upwards [hb] with y hy
  change ‖H s.toNNReal ω y‖ₑ ≤ (u s.toNNReal ω y : ℝ≥0∞) ^ γ
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg (u s.toNNReal ω y)) hg]
  exact ENNReal.ofReal_le_ofReal hy

/-- Right continuity is used for the bound, not a single exceptional
set for the uncountable collection of weak identities. -/
theorem Data.flow (h : Data P F a γ q T S X u H J M)
    (hj : ∀ᵐ ω ∂P, IsCadlag (fun t => J t ω)) :
    ∀ᵐ ω ∂P, Pair.Flow 0 T J M (Y X) (d u) (fun ω => S ω univ) ω := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have he := (ae_ball_iff (hD.mono (show D ∩ Iic T ⊆ D from inter_subset_left))).mpr
    (fun t ht => h.mass t ht.2)
  filter_upwards [he,h.mass T le_rfl,h.cadlag,hj,h.finite,h.mild] with ω hw hT hx hJ hS hM
  letI : IsFiniteMeasure (S ω) := hS
  refine ⟨?_,input S T ω,input_le S T ω,?_⟩
  · intro t ht
    let B : ℝ := (S ω).real univ
    have h1 (v : ℝ≥0) (e : ((X v ω).mass : ℝ) = J v ω + (S ω).real (Prod.fst ⁻¹' Ioc 0 v)) :
        ((X v ω).mass : ℝ) ≤ B + |J v ω| := by
      rw [e,add_comm]
      exact add_le_add (measureReal_mono (subset_univ _)) (le_abs_self _)
    have h2 : ((X t ω).mass : ℝ) ≤ B + |J t ω| := by
      rcases ht.2.eq_or_lt with h'|h'
      · subst t
        exact h1 T hT
      by_contra! lt
      have hc := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω:=ℝ))
      have hlt : ∀ᶠ v in 𝓝[>] t, B + |J v ω| < ((X v ω).mass : ℝ) :=
        (tendsto_const_nhds.add (hJ.isRightContinuous t).abs).eventually_lt
          ((hc.tendsto _).comp (hx.isRightContinuous t)) lt
      obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlt
      obtain ⟨v,hv,hv₁,hv₂⟩ := hd.exists_between (lt_min hb h')
      exact (hsub ⟨hv₁,(lt_min_iff.mp hv₂).1⟩).not_ge
        (h1 v (hw v ⟨hv,(lt_min_iff.mp hv₂).2.le⟩))
    rw [Y,← ENNReal.ofReal_coe_nnreal,Real.eNorm_eq_ofReal_abs]
    apply (ENNReal.ofReal_le_ofReal h2).trans
    refine ENNReal.ofReal_add_le.trans ?_
    exact add_le_add (by rw [show B = (S ω univ).toReal from rfl,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]) le_rfl
  filter_upwards [hM] with z hz
  rw [d,← ENNReal.ofReal_coe_nnreal,hz,add_comm (M T ω),Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

def Result (P : Measure Ω) (F : Filtration ℝ≥0 m) (a q : ℝ) (T : ℝ≥0)
    (S : Kernel Ω Z) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (H : ℝ≥0 → Ω → ℝ → ℝ) (L : ℝ≥0∞) : Prop :=
  let R := fun ω => Pair.total (Y X) (d u) 0 T ω ^ q
  let A := fun ω => S ω univ ^ q
  let B := fun ω => Tail.clock a 0 T H ω ^ (1/a)
  L ≠ ∞ ∧ (∫⁻ ω, R ω ∂P) ≤ L * (1 + ∫⁻ ω, A ω ∂P) ∧
    (∫⁻ ω, B ω ∂P) ≠ ∞ ∧
    (∀ᵐ ω ∂P, condLExp (F 0) P R ω ≤ L * (1 + condLExp (F 0) P A ω)) ∧
    (∀ᵐ ω ∂P, condLExp (F 0) P B ω < ∞)

def Means (P : Measure Ω) (F : Filtration ℝ≥0 m) (S : Kernel Ω Z) (X : Paths.Process Ω)
    (T : ℝ≥0) : Prop :=
  ∀ t ≤ T, ∀ f : ℝ → ℝ≥0∞, Measurable f →
    let U := fun ω => ∫⁻ x, f x ∂(X t ω : Measure ℝ)
    (∫⁻ ω, U ω ∂P) = (∫⁻ ω, reward S t f ω ∂P) ∧
    condLExp (F 0) P U =ᵐ[P] condLExp (F 0) P (reward S t f)

variable [IsProbabilityMeasure P]

theorem moments {K : ℝ≥0∞} (h : Data P F a γ q T S X u H J M)
    (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hq : a*γ < q) (hK : K ≠ ∞)
    (hj : ∀ᵐ ω ∂P, IsCadlag (fun t => J t ω))
    (hp : Pair.Maximal P F a q 0 T H J M K) :
    Result P F a q T S X u H (Pair.price T a γ q K) := by
  have ha0 := zero_lt_one.trans ha
  have hq' : 1 ≤ q := le_trans (by rw [mul_comm]; exact (div_le_iff₀ ha0).mp hg) hq.le
  exact Pair.source ha ha' hg hg' hq' hK bot_le (S.measurable_coe MeasurableSet.univ)
    h.moment.ne h.clock (h.shape ((one_div_pos.mpr ha0).le.trans hg)) hp (h.flow hj)

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}
    {α : Stable.Index} {D : MarkedPRM α P F}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem Data.energy (h : Data P F 2 γ q T S X u H J M) :
    ∀ᵐ ω ∂P, pathEnergy H T ω ≠ ∞ := by
  filter_upwards [h.clock] with ω hw
  simpa only [Tail.clock,pathEnergy,spatialEnergy,NNReal.coe_zero,ENNReal.rpow_ofNat,
    eNorm_pow] using hw

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem window_clock (H : ℝ≥0 → Ω → ℝ → ℝ) (T : ℝ≥0) (ω : Ω) :
    Tail.clock 2 0 T (timeWindow 0 T H) ω = Tail.clock 2 0 T H ω := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have h0 := Real.toNNReal_pos.mpr (show 0 < s from hs.1)
  have ht := Real.toNNReal_le_iff_le_coe.mpr hs.2
  simp [timeWindow,h0,ht]

theorem white {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ ℝ}
    (h : Data P F 2 γ q T S X u H J M)
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hq : 2*γ < q) (_hqa : q < 2)
    (j : Tail.Walsh W b h.coeff h.clock J)
    (k : Tail.Walsh W basis (Pair.heat_pred h.coeff T)
      (Pair.heat_fin (by norm_num : (0:ℝ)<2) h.clock) M)
    (weak : Prefix S P X T ((WhiteData.through W h.coeff h.energy).noise T)) :
    Result P F 2 q T S X u H (Pair.price T 2 γ q (Pair.whiteK q)) ∧ Means P F S X T := by
  have hq' : 1 ≤ q := by linarith
  have est := moments (K:=Pair.whiteK q) h (by norm_num) le_rfl hg hg' hq ENNReal.ofReal_ne_top
    (ae_of_all _ fun ω => (j.2.1 ω).isCadlag) (Pair.white_maximal hq' j k)
  refine ⟨est,fun t ht f hf => Center.white_means S (WhiteData.through W h.coeff h.energy)
    ?_ h.finite weak h.cadlag h.zero ht ((h.adapted t).mono (F.le t) le_rfl) hq' h.moment hf⟩
  simp_rw [window_clock]
  exact est.2.2.1

theorem jump (h : Data P F α.val γ q T S X u H J M)
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hq : α.val*γ < q) (hqa : q < α.val)
    (j : Compensated D (markedSlice (fun ω s y => H s ω y) 0 T univ) J)
    (k : Tail.Jump basis D (Pair.heat T H) 0 T univ M)
    (weak : ∀ {r : ℝ≥0}, r ≤ T → ∀ {φ}, IsTest φ →
      ∃ I, Compensated D (marked H T (block 0 r φ)) I ∧
        ∀ᵐ ω ∂P, IntegrableOn (drift X φ ω) (Ioc (0:ℝ) (r:ℝ)) volume ∧
          pair (X r ω) φ = 1/2 * (∫ x in Ioc (0:ℝ) (r:ℝ), drift X φ ω x)
            + (I T ω + ∫ z, block 0 r φ z ∂S ω)) :
    Result P F α.val q T S X u H (Pair.price T α.val γ q (Pair.jumpK α q)) ∧
      Means P F S X T := by
  have ha := zero_lt_one.trans α.property.1
  have hq' : 1 ≤ q := le_trans (by rw [mul_comm]; exact (div_le_iff₀ ha).mp hg) hq.le
  have hc : ∀ᵐ ω ∂P, amplitudeClock α (fun w s y => H s w y) 0 T ω < ∞ := by
    filter_upwards [h.clock] with ω hw
    rw [amplitudeClock_eq]
    exact lt_top_iff_ne_top.mpr hw
  obtain ⟨L,hL,_,_,hcad⟩ := D.exists_slice (H:=fun ω s y => H s ω y)
    h.coeff MeasurableSet.univ hc
  have hj : ∀ᵐ ω ∂P, IsCadlag (fun t => J t ω) := by
    filter_upwards [j.unique hL] with ω hw
    rw [show (fun t => J t ω) = (fun t => L t ω) from funext hw]
    exact hcad ω
  have est := moments (K:=Pair.jumpK α q) h α.property.1 α.property.2.le hg hg' hq ENNReal.ofReal_ne_top hj
    (Pair.jump_maximal hq' hqa h.coeff h.clock j k)
  exact ⟨est,fun t ht f hf => Center.jump_means S D h.coeff hc est.2.2.1 h.finite weak
    h.cadlag h.zero ht ((h.adapted t).mono (F.le t) le_rfl) hq' h.moment hf⟩

end SHEUnified.Group11.Source.Moment

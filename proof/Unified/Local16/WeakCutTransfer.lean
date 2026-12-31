import Unified.WeakCutR3.PairBounds
import Unified.Local16.WeakCutMass
import Unified.Local16.GapMeasure
import Unified.Local16.Gap
import Unified.LipMild

/-! Transfer of the shared bound to the ordered pair. The incoming
heat flow is estimated by the actual difference measure at r. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local16 Unified.Local17.ShortRestart Unified.Couple Unified.Stable
open Unified.Conv
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace SHEUnified.Group11.WeakCutActual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {a q γ B ξ : ℝ} {K : ℝ≥0∞}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ} {A : Set ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M N : ℝ≥0 → Ω → Conv.Space}
    {α : Stable.Index}

def H (A : Set ℝ) (ξ γ : ℝ) (u v : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  regularGap A ξ γ u v ω s y

def mass (X Y : Paths.Process Ω) (ω : Ω) (s : ℝ≥0) :=
  ENNReal.ofReal (massDifference X Y ω s)

theorem pred (hA : MeasurableSet A) (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (ξ γ : ℝ) : Tail.Pred F (H A ξ γ u v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h (w : Paths.Field Ω) (hw : Paths.PredictableField F.predictable w) :
      Measurable (fun z : (ℝ≥0 × Ω) × ℝ => shifted A ξ γ z.2 (w z.1.1 z.1.2 z.2)) :=
    (shifted_measurable hA ξ γ).comp
      (measurable_snd.prodMk (NNReal.continuous_coe.measurable.comp hw))
  exact (h u hu).sub (h v hv)

theorem positive (A : Set ℝ) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    ∀ (y : ℝ) (x : ℝ≥0), 0 ≤ shifted A ξ γ y x := by
  intro y x
  have h := (shifted_increment A y hξ hg hg' x.val_nonneg).1
  rw [show shifted A ξ γ y 0 = 0 by simp [shifted],sub_zero] at h
  exact h

omit m in
theorem heat_sub (hn : ∀ (y : ℝ) (x : ℝ≥0), 0 ≤ shifted A ξ γ y x)
    (T : ℝ≥0) (u v : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    Pair.heat T (H A ξ γ u v) s ω y =
      Conv.integrand T 1 (amp (shifted A ξ γ) u) s ω y -
        Conv.integrand T 1 (amp (shifted A ξ γ) v) s ω y := by
  simp only [Pair.heat,H,regularGap,Conv.integrand,amp,Real.rpow_one,
    Real.coe_toNNReal _ (hn _ _),sub_smul]

theorem shape (hx : Paths.WeakData P F a μ X u) (hy : Paths.WeakData P F a ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ s, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ))
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (r T : ℝ≥0) (A : Set ℝ) :
    ∀ᵐ ω ∂P, Pair.Shape γ r T (H A ξ γ u v) (mass X Y) (WeakCut.d u v) ω := by
  filter_upwards [WeakCut.slices hx hy ho] with ω hw
  refine ⟨WeakCut.d_meas hx.predictable hy.predictable ω,?_⟩
  have hs : Ioc (r:ℝ) (T:ℝ) ⊆ Ioi (0:ℝ) := fun _ h => r.2.trans_lt h.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hw] with s h
  refine ⟨h.2.le,?_⟩
  filter_upwards [h.1] with y hy'
  rw [Real.eNorm_eq_ofReal_abs]
  exact WeakCut.gap hξ hg hg' hy'

theorem initial_sub (T r : ℝ≥0) (U V : FiniteMeasure ℝ)
    (ho : (V : Measure ℝ) ≤ (U : Measure ℝ)) :
    ‖initialPart T r U - initialPart T r V‖ₑ ≤ ENNReal.ofReal (Pair.C T) *
      ENNReal.ofReal ((U.mass : ℝ) - (V.mass : ℝ)) := by
  let W : FiniteMeasure ℝ := ⟨(U:Measure ℝ) - (V:Measure ℝ),inferInstance⟩
  have hs : (W : Measure ℝ) + (V : Measure ℝ) = (U : Measure ℝ) := Measure.sub_add_cancel_of_le ho
  have e : initialPart T r U - initialPart T r V = initialPart T r W := by
    apply sub_eq_iff_eq_add.mpr
    unfold initialPart
    rw [← integral_add_measure (atom_integrable T r W) (atom_integrable T r V),hs]
  rw [e,← gap_total U V ho,initialPart]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  change _ ≤ ENNReal.ofReal (Pair.C T) * (W:Measure ℝ) univ
  rw [← lintegral_const]
  apply lintegral_mono
  intro y
  change ‖atom T r y‖ₑ ≤ ENNReal.ofReal (Pair.C T)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Pair.atom_le ..)

omit m in
theorem flow {ω : Ω} (hB : massDifference X Y ω r ≤ B)
    (ho : (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (he : ∀ s ∈ Icc r T, J s ω = massDifference X Y ω s - massDifference X Y ω r)
    (hx : Local17.Short.Restarted r T X u M ω)
    (hy : Local17.Short.Restarted r T Y v N ω) :
    Pair.Flow r T J (fun s ω => M s ω - N s ω) (mass X Y) (WeakCut.d u v)
      (fun _ => ENNReal.ofReal B) ω := by
  let I := initialPart T r (X r ω)
  let L := initialPart T r (Y r ω)
  refine ⟨?_,I - L,(initial_sub T r _ _ ho).trans (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal hB) _),?_⟩
  · intro t ht
    rw [mass,Real.eNorm_eq_ofReal_abs]
    apply le_trans _ ENNReal.ofReal_add_le
    apply ENNReal.ofReal_le_ofReal
    have h := le_abs_self (J t ω)
    rw [he t ht] at h
    rw [he t ht]
    linarith
  have eq : I - L + (M T ω - N T ω) = (I + M T ω) - (L + N T ω) := by abel
  have hvol := Pair.strip_vol r T
  have hmem : ∀ᵐ z ∂Local17.Short.strip r T, z.1 ∈ Ioc (r:ℝ) (T:ℝ) := by
    unfold Local17.Short.strip
    have ht : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo (r:ℝ) (T:ℝ)),
        s ∈ Ioc (r:ℝ) (T:ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact ⟨hs.1,hs.2.le⟩
    exact (Measure.quasiMeasurePreserving_fst (ν:=(volume : Measure ℝ))).ae ht
  filter_upwards [ae_mono hvol hx,ae_mono hvol hy,hmem,
    ae_mono hvol (Lp.coeFn_sub (I + M T ω) (L + N T ω))] with z h₁ h₂ hz h₃
  have hz' : z ∈ Prod.fst ⁻¹' Ioc (r:ℝ) (T:ℝ) := hz
  change Unified.Local17.ShortRestart.density r T u ω z = (I + M T ω : Conv.Space) z at h₁
  change Unified.Local17.ShortRestart.density r T v ω z = (L + N T ω : Conv.Space) z at h₂
  rw [Unified.Local17.ShortRestart.density,indicator_of_mem hz'] at h₁ h₂
  change (u z.1.toNNReal ω z.2 : ℝ) = (I + M T ω : Conv.Space) z at h₁
  change (v z.1.toNNReal ω z.2 : ℝ) = (L + N T ω : Conv.Space) z at h₂
  have hsub : ((I + M T ω) - (L + N T ω) : Conv.Space) z =
      (I + M T ω : Conv.Space) z - (L + N T ω : Conv.Space) z := h₃
  change ENNReal.ofReal ((u z.1.toNNReal ω z.2 : ℝ) - v z.1.toNNReal ω z.2) ≤
    ‖(I - L + (M T ω - N T ω) : Conv.Space) z‖ₑ
  rw [eq,hsub,h₁,h₂,Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

def bound (a γ q B : ℝ) (K : ℝ≥0∞) :=
  Pair.price 2 a γ q K * (1 + (ENNReal.ofReal B)^q)

theorem bound_ne (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hq : 0 < q) (B : ℝ) (hK : K ≠ ∞) : bound a γ q B K ≠ ∞ :=
  ENNReal.mul_ne_top (Pair.price_ne 2 ha ha' hg hg' hq hK)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top⟩)

variable [IsProbabilityMeasure P]

set_option maxHeartbeats 1600000 in
theorem transfer_on_cap (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hq : 1 < q) (hK : K ≠ ∞) (hr : r ≤ 2)
    (hc : MeasurableSet[F r] (WeakCut.cap X Y r B))
    (ho : ∀ᵐ ω ∂P, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : ∀ᵐ ω ∂P, Pair.Shape γ r 2 (H A ξ γ u v) (mass X Y) (WeakCut.d u v) ω)
    (hf : ∀ᵐ ω ∂P, Tail.clock a r 2 (H A ξ γ u v) ω ≠ ∞)
    (hj : ∀ᵐ ω ∂P, ∀ t ∈ Icc r (2:ℝ≥0),
      J t ω = massDifference X Y ω t - massDifference X Y ω r)
    (hm : ∀ᵐ ω ∂P, Local17.Short.Restarted r 2 X u M ω)
    (hn : ∀ᵐ ω ∂P, Local17.Short.Restarted r 2 Y v N ω)
    (h : Pair.Maximal P F a q r 2 (H A ξ γ u v) J (fun s ω => M s ω - N s ω) K) :
    ∀ᵐ ω ∂P, massDifference X Y ω r ≤ B →
      condLExp (F r) P (WeakCut.target X Y r q) ω ≤ bound a γ q B K := by
  have hq0 := zero_lt_one.trans hq
  let U := condLExp (F r) P (WeakCut.target X Y r q)
  have hu : Measurable[F r] U := measurable_condLExp _ _ _
  have he : (WeakCut.cap X Y r B).indicator U ≤ᵐ[P.trim (F.le r)] fun _ => bound a γ q B K := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hu.indicator hc)
    intro E hE _
    rw [setLIntegral_indicator hc,setLIntegral_const,trim_measurableSet_eq (F.le r) hE]
    unfold U
    rw [setLIntegral_condLExp_trim (F.le r) P _ (hc.inter hE)]
    let G := WeakCut.cap X Y r B ∩ E
    have hG : MeasurableSet[F r] G := hc.inter hE
    have hs : (∫⁻ _ω, (ENNReal.ofReal B)^q ∂P) ≠ ∞ := by
      rw [lintegral_const,measure_univ,mul_one]
      exact ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
    have hw : ∀ᵐ ω ∂P.restrict G, Pair.Flow r 2 J (fun s ω => M s ω - N s ω)
        (mass X Y) (WeakCut.d u v) (fun _ => ENNReal.ofReal B) ω := by
      filter_upwards [ae_restrict_mem (F.le r _ hG),ae_restrict_of_ae ho,
        ae_restrict_of_ae hj,ae_restrict_of_ae hm,ae_restrict_of_ae hn] with ω hω h0 h1 h2 h3
      exact flow (B:=B) (ω:=ω) hω.1 h0 h1 h2 h3
    have h0 := Pair.event (S:=fun _ => ENNReal.ofReal B) ha ha' hg hg' hq0 hK hr measurable_const hs hf hd h hG hw
    refine le_trans (b:=∫⁻ ω in G, Pair.total (mass X Y) (WeakCut.d u v) r 2 ω ^ q ∂P)
      (lintegral_mono ?_) (h0.trans ?_)
    · intro ω
      change WeakCut.target X Y r q ω ≤ Pair.total (mass X Y) (WeakCut.d u v) r 2 ω ^ q
      unfold WeakCut.target
      refine iSup_le fun t => iSup_le fun ht => ENNReal.rpow_le_rpow ?_ hq0.le
      exact (le_iSup₂_of_le t ht le_rfl : mass X Y ω t ≤ ⨆ s ∈ Icc r 2, mass X Y ω s).trans
        le_self_add
    rw [setLIntegral_const,bound,mul_assoc,add_mul,one_mul]
    exact mul_le_mul_right (add_le_add (measure_mono inter_subset_right)
      (mul_le_mul_right (measure_mono inter_subset_right) _)) _
  filter_upwards [ae_le_of_ae_le_trim he] with ω hw hω
  simpa only [indicator_of_mem (show ω ∈ WeakCut.cap X Y r B from hω)] using hw

theorem transfer (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hq : 1 < q) (hK : K ≠ ∞) (hr : r ≤ 2) (hξ : 0 < ξ)
    (hx : Paths.WeakData P F a μ X u) (hy : Paths.WeakData P F a ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ s, (Y s ω : Measure ℝ) ≤ (X s ω : Measure ℝ))
    (hf : ∀ᵐ ω ∂P, Tail.clock a r 2 (H A ξ γ u v) ω ≠ ∞)
    (hj : ∀ᵐ ω ∂P, ∀ t ∈ Icc r (2:ℝ≥0),
      J t ω = massDifference X Y ω t - massDifference X Y ω r)
    (hm : ∀ᵐ ω ∂P, Local17.Short.Restarted r 2 X u M ω)
    (hn : ∀ᵐ ω ∂P, Local17.Short.Restarted r 2 Y v N ω)
    (h : Pair.Maximal P F a q r 2 (H A ξ γ u v) J (fun s ω => M s ω - N s ω) K)
    (B : ℝ) :
    ∀ᵐ ω ∂P, massDifference X Y ω r ≤ B →
      condLExp (F r) P (WeakCut.target X Y r q) ω ≤ bound a γ q B K := by
  have hc : MeasurableSet[F r] (WeakCut.cap X Y r B) :=
    measurableSet_le ((Clock.measurable_mass.comp (hx.adapted r)).sub
      (Clock.measurable_mass.comp (hy.adapted r))) measurable_const
  have hγ := (one_div_pos.mpr (zero_lt_one.trans ha)).le.trans hg
  have hd := shape hx hy ho hξ hγ hg'.le r 2 A
  exact transfer_on_cap ha ha' hg hg' hq hK hr hc (ho.mono fun _ hw => hw r)
    hd hf hj hm hn h

end SHEUnified.Group11.WeakCutActual

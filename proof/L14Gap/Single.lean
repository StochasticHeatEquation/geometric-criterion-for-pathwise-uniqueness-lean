import L14Gap.Interpolate
import Group12Main.TerminalSpectral
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12 SHEUnified.Group12.Terminal SHEUnified.Group12.Increment
open SHEUnified.ZoomBridge
namespace SHEUnified.L14Gap
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
universe v
variable {D : ℝ}
variable {i : Option Stable.Index} {α γ b k s t a d : ℝ} {μ ν : FM} {K : Law}
local notation "mom" => Unified.Local17.Physical.moment
set_option maxHeartbeats 180000

theorem push_single (hd : 0 < D) (actual : actualLaw.{0} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (ht : 0 < t) (et : 1-b=t) (es : t*s=b)
    (le : ν.toMeasure ≤ μ.toMeasure) (ne : μ ≠ ν)
    {η : ℝ} (he : 0 < η) (ha : a ≤ η^8)
    {B ε : ℝ} (pb : 0 < B) (pe : 0 < ε)
    (bound : ∀ z, mom z 128 ≤ B*mom z (D/s) + ε*mom z (outerWidth b))
    (balance : ε * b ^ (-powerIndex α γ) = η^8/2)
    (price : B * (s ^ (-powerIndex α γ) * (a*d)) ≤ η^8/2 * gap μ ν)
    {p : Measure (FM × FM)} [IsProbabilityMeasure p]
    (mx : p.map Prod.fst = K 1 (focus t (powerIndex α γ) 0 μ))
    (mu : p.map Prod.snd = K 1 (focus t (powerIndex α γ) 0 ν))
    (ord : ∀ᵐ z ∂p, z ∈ ordered)
    (low : p.real {z | a*d < mom z.1 D - mom z.2 D} ≤ a) :
    weakStep K (powerIndex α γ) b η μ ν := by
  let k := powerIndex α γ
  let J := rescaled K k t
  let f := fun z : FM × FM => (focus s k 0 z.1,focus s k 0 z.2)
  have mf : Measurable f := ((focus_meas s k 0).comp measurable_fst).prodMk
    ((focus_meas s k 0).comp measurable_snd)
  have law := restore_law (actual_scaling actual) ht hs et es
  have x : (p.map f).map Prod.fst = full K k b μ := by
    rw [← law,Measure.map_map measurable_fst mf,full,Kernel.map_apply _ (focus_meas _ _ _)]
    change _ = (K 1 (focus t k 0 μ)).map _
    rw [← mx,Measure.map_map (focus_meas _ _ _) measurable_fst]
    rfl
  have u : (p.map f).map Prod.snd = full K k b ν := by
    rw [← law,Measure.map_map measurable_snd mf,full,Kernel.map_apply _ (focus_meas _ _ _)]
    change _ = (K 1 (focus t k 0 ν)).map _
    rw [← mu,Measure.map_map (focus_meas _ _ _) measurable_snd]
    rfl
  have op : ∀ᵐ z ∂p.map f, z ∈ ordered :=
    (ae_map_iff mf.aemeasurable ordered_closed.measurableSet).mpr
      (ord.mono fun z hz => ordered_focus_difference (ordered_sum hz) s k)
  have pr := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable (μ:=p)).mpr inferInstance

  let G := {z : FM × FM | B * (mom z.1 (D/s) - mom z.2 (D/s)) ≤ η^8/2 * gap μ ν}
  have hw : (0:ℝ) < D/s := by positivity
  have mm := moment_meas hw
  have mg : MeasurableSet G := measurableSet_le (measurable_const.mul
    ((mm.comp measurable_fst).sub (mm.comp measurable_snd))) measurable_const
  refine ⟨p.map f,pr,x,u,op,G,mg,
    small_on_cut actual hb le x u op mg hw pe pb bound balance (fun z hz => hz),?_⟩
  rw [map_measureReal_apply mf mg.compl]
  refine (measureReal_mono ?_).trans (low.trans ha)
  intro z hz
  change a*d < mom z.1 D - mom z.2 D
  apply lt_of_not_ge
  intro h
  apply hz
  change B * (mom (focus s k 0 z.1) (D/s) - mom (focus s k 0 z.2) (D/s)) ≤ _
  rw [focus_probe hs hw,focus_probe hs hw,mul_div_cancel₀ _ hs.ne',← mul_sub]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.le _)) pb.le).trans price

theorem tiny_single (hd : 0 < D) (actual : actualLaw.{0} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (bound : relativePrice K D) :
    tiny K (powerIndex α γ) b := by
  let t := 1-b
  let s := b/t
  let k := powerIndex α γ
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_le_self _ hb.1.le⟩
  have hs : 0 < s := div_pos hb.1 ht.1
  have es : t*s = b := mul_div_cancel₀ b ht.1.ne'
  have ps : 0 < s^(-k) := Real.rpow_pos_of_pos hs _
  obtain ⟨C,pc,heat⟩ := Drift.translated_heat ht k 0
  intro η he
  let ε := η^8/2/b^(-k)
  have bp : 0 < b^(-k) := Real.rpow_pos_of_pos hb.1 _
  have pe : 0 < ε := by unfold ε; positivity
  have balance : ε*b^(-k) = η^8/2 := div_mul_cancel₀ _ bp.ne'
  obtain ⟨B,pb,interp⟩ := interpolate hb (by positivity : 0 < D/s) pe
  let a := min (η^8) (η^8/2/(B*s^(-k)*(C+1)))
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨r,hr,pick⟩ := bound a pa
  refine ⟨r/(C+1),by positivity,?_⟩
  intro μ ν le ne loc small
  let δ := variation μ ν
  have sum : ν+δ = μ := by
    apply Subtype.ext
    rw [add_comm]
    exact variation_add_of_order le
  have nd : δ ≠ 0 := fun e => ne (sum.symm.trans (by rw [e,add_zero]))
  let x := focus t k 0 ν
  let y := focus t k 0 δ
  have ny : y ≠ 0 := focus_nonzero ht.1 k nd
  have py : 0 < mom y 4 := moment_pos ⟨y,ny⟩ (by norm_num)
  have hi : ¬ (1 ≤ mom y 4 ∨ mom x 4 ≤ mom y 4 ^ (1/4:ℝ)) := loc.2.2
  push Not at hi
  have nx : x ≠ 0 := by
    intro h
    have h' := hi.2
    rw [h,Unified.Local17.Physical.moment_zero] at h'
    exact h'.not_ge (Real.rpow_nonneg py.le _)
  have hy : mom y 4 ≤ (C+1)*gap μ ν := (heat δ).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (gap_pos ne).le)
  have yr := hy.trans_lt ((lt_div_iff₀' (by positivity : 0 < C+1)).mp small)
  obtain ⟨p,pr,hx,hu,ordered,tail⟩ := pick x y nx ny hi.1 yr hi.2
  have ex : p.map Prod.fst = K 1 (focus t k 0 μ) := by
    rw [← sum,focus_sum]
    exact hx
  have scale : B * (s^(-k) * (a * mom y 4)) ≤ η^8/2 * gap μ ν := by
    have ha : a * (B*s^(-k)*(C+1)) ≤ η^8/2 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    calc
      _ ≤ B * (s^(-k) * (a * ((C+1)*gap μ ν))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy pa.le) ps.le) pb.le
      _ = a * (B*s^(-k)*(C+1)) * gap μ ν := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (gap_pos ne).le
  exact push_single hd actual hb hs ht.1 rfl es le ne he (min_le_left ..) pb pe interp balance scale ex hu ordered tail

theorem smooth_single (hd : 0 < D) (actual : actualLaw.{0} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (bound : relativePrice K D) :
    Smoothing (transition K (powerIndex α γ) b) V (modulus Y cost (1/8)) := by
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have t := tiny_single hd actual hb bound
  apply smoothing_of_hybrid bi (fun μ => ((actual_states actual).1 μ).heat b bi)
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨e,hg,rfl,rfl,_⟩
  · exact hybrid_of_tiny (i:=none) hg hb t
  exact hybrid_of_tiny (i:=some e) hg hb t


theorem spectrum_single (hd : 0 < D) (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (strict : 1/α < γ → ∀ K, actualLaw.{0} K α γ → relativePrice K D) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b := by
  rcases hg.1.eq_or_lt with he|hs
  · subst γ
    exact equality_witness ha
  obtain ⟨K,ρ,H,G,w⟩ := spectral_at_one_ratio.{v} ha hg
    (fun _ K a => smooth_single (b:=1/1024) hd a (by constructor <;> norm_num) (strict hs K a))
  exact ⟨K,ρ,H,G,w,fun b hb => paper_of_smooth w.1 hb
    (smooth_single hd w.1 hb (strict hs K w.1))⟩

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.push_single
#print axioms SHEUnified.L14Gap.tiny_single
#print axioms SHEUnified.L14Gap.smooth_single
#print axioms SHEUnified.L14Gap.spectrum_single

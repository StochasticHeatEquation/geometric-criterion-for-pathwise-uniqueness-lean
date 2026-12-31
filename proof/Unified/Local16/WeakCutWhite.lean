import Unified.Local16.WeakCutTransfer
import Unified.Local16.RegBoundsMass
import Unified.LipEnergy
import Unified.MildWalshRestart

/-! Gaussian version of the ordered cut estimate. The three private
common-stop lemmas below are replayed from Unified.LipWhite since
the public white_before theorem fixes the left endpoint at zero. -/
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

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
section
variable {τ : Ω → WithTop ℝ≥0}
    {H₀ K₀ J₀ : ℝ≥0 → Ω → ℝ → ℝ} (W : WhiteNoise P F)

omit [F.IsRightContinuous] [F.IsComplete P] in
private theorem stopped_sub (p : PredictableField F H₀) (q : PredictableField F K₀)
    (r : PredictableField F J₀)
    (f : MemLp (zeroExtendField H₀) 2 (volume.prod (P.prod volume)))
    (g : MemLp (zeroExtendField K₀) 2 (volume.prod (P.prod volume)))
    (j : MemLp (zeroExtendField J₀) 2 (volume.prod (P.prod volume)))
    (he : ∀ s ω y, J₀ s ω y = H₀ s ω y - K₀ s ω y) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, integralUpTo W p f T ω - integralUpTo W q g T ω =
      integralUpTo W r j T ω := by
  have eq : integralUpTo W r j T = integralUpTo W p f T - integralUpTo W q g T := by
    unfold integralUpTo predictableIntegral
    rw [← map_sub]
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp j 0 T).toLp _ =
      (timeWindow_memLp f 0 T).toLp _ - (timeWindow_memLp g 0 T).toLp _
    rw [← MemLp.toLp_sub]
    apply MemLp.toLp_congr
    filter_upwards with z
    simp only [Pi.sub_apply,zeroExtendField,timeWindow,he]
    split_ifs <;> simp
  rw [eq]
  exact (Lp.coeFn_sub _ _).symm

omit [F.IsComplete P] in
private theorem before_mem (p : PredictableField F H₀) {n : ℕ} (hτ : IsStoppingTime F τ)
    (hb : ∀ ω, τ ω ≤ energyStop H₀ n ω) :
    MemLp (zeroExtendField (stopField τ H₀)) 2 (volume.prod (P.prod volume)) := by
  rw [← stopField_stopField (σ := τ) (τ := energyStop H₀ n) hb]
  exact stopField_memLp hτ (p.memLp_energyStop n)

private theorem local_before (hτ : IsStoppingTime F τ)
    (p : PredictableField F H₀) (q : PredictableField F K₀) (r : PredictableField F J₀)
    (f : LocallySquareIntegrable P H₀) (g : LocallySquareIntegrable P K₀)
    (j : LocallySquareIntegrable P J₀)
    (he : ∀ (s : ℝ≥0) ω y, (s : WithTop ℝ≥0) ≤ τ ω → J₀ s ω y = H₀ s ω y - K₀ s ω y)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ τ ω →
      localIntegral W p f T ω - localIntegral W q g T ω = localIntegral W r j T ω := by
  let σ := fun n ω => min (τ ω) (min (energyStop H₀ n ω)
    (min (energyStop K₀ n ω) (energyStop J₀ n ω)))
  have a (n : ℕ) : IsStoppingTime F (σ n) := hτ.min ((p.isStoppingTime_energyStop n).min
    ((q.isStoppingTime_energyStop n).min (r.isStoppingTime_energyStop n)))
  have b (n : ℕ) := before_mem (P := P) (n := n) p (a n)
    (fun _ => (min_le_right ..).trans (min_le_left ..))
  have c (n : ℕ) := before_mem (P := P) (n := n) q (a n)
    (fun _ => (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have d (n : ℕ) := before_mem (P := P) (n := n) r (a n)
    (fun _ => (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have e (n : ℕ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
      stopField (σ n) J₀ s ω y = stopField (σ n) H₀ s ω y - stopField (σ n) K₀ s ω y := by
    unfold stopField
    split_ifs with h
    · exact he s ω y (h.2.trans (min_le_left ..))
    · simp
  filter_upwards [(f.isLocalizingSequence p).tendsto_top,
    (g.isLocalizingSequence q).tendsto_top, (j.isLocalizingSequence r).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W p f (a n) (b n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W q g (a n) (c n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W r j (a n) (d n) T,
    ae_all_iff.mpr fun n => stopped_sub W (p.stopField (a n)) (q.stopField (a n))
      (r.stopField (a n)) (b n) (c n) (d n) (e n) T] with ω hp hq hr hf hg hj hs ht
  have ht' := lt_mem_nhds (WithTop.coe_lt_top T)
  obtain ⟨n,hn,hk,hl⟩ := ((hp.eventually ht').and
    ((hq.eventually ht').and (hr.eventually ht'))).exists
  have hσ : (T : WithTop ℝ≥0) ≤ σ n ω := le_min ht (le_min hn.le (le_min hk.le hl.le))
  rw [hf n hσ,hg n hσ,hj n hσ,hs n]

end
variable {W : WhiteNoise P F}

theorem white_restart (hm : MeasurableSet A)
    (hn : ∀ (y : ℝ) (x : ℝ≥0), 0 ≤ shifted A ξ γ y x)
    (h : WeakCutWhite W (shifted A ξ γ) μ X u) (r T : ℝ≥0) :
    ∃ M, Tail.Walsh W basis
        (integrand_pred (amp_pred (shifted_measurable hm ξ γ) h.paths.predictable) T 1)
        (clock_tail (h.conv_clock (shifted_measurable hm ξ γ) hn T) r) M ∧
      ∀ᵐ ω ∂P, Local17.Short.Restarted r T X u M ω := by
  have hb := shifted_measurable hm ξ γ
  have p := integrand_pred (amp_pred hb h.paths.predictable) T 1
  have f := clock_tail (h.conv_clock hb hn T) r
  obtain ⟨M,j⟩ := Tail.walsh_exists basis W p f
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  refine ⟨M,j,identify_space ((Unified.Conv.RootPath.field_integrable h.paths).mono fun _ hw => hw T) ?_⟩
  intro G
  obtain ⟨hg,he⟩ := duality op h.paths.cadlag h.paths.initial (Mild.weak_cut_current_pair h.paths T) G r
  obtain ⟨_,_,hi⟩ := hJ _ hg
  have hM := j.scalarize (Conv.test G)
  rw [white_scalar] at hM
  obtain ⟨_,_,hm'⟩ := hM
  filter_upwards [he,hi,hm'] with ω hw hv hu
  rw [hw,hv,inner_add_right,initial_pair,hu T]

/-- The Hilbert difference is identified against each basis vector, with
time continuity after passing to a single countable dense set. -/
theorem white_sub
    (hn : ∀ (y : ℝ) (x : ℝ≥0), 0 ≤ shifted A ξ γ y x)
    {pu : Tail.Pred F (Conv.integrand T 1 (amp (shifted A ξ γ) u))}
    {pv : Tail.Pred F (Conv.integrand T 1 (amp (shifted A ξ γ) v))}
    {fu : ∀ᵐ ω ∂P, Tail.clock 2 r T (Conv.integrand T 1 (amp (shifted A ξ γ) u)) ω ≠ ∞}
    {fv : ∀ᵐ ω ∂P, Tail.clock 2 r T (Conv.integrand T 1 (amp (shifted A ξ γ) v)) ω ≠ ∞}
    (hx : Tail.Walsh W basis pu fu M) (hy : Tail.Walsh W basis pv fv N)
    (p : Tail.Pred F (H A ξ γ u v)) (f : ∀ᵐ ω ∂P, Tail.clock 2 r T (H A ξ γ u v) ω ≠ ∞) :
    Tail.Walsh W basis (Pair.heat_pred p T) (Pair.heat_fin (by norm_num : (0:ℝ) < 2) f)
      (fun s ω => M s ω - N s ω) := by
  obtain ⟨L,hl⟩ := Tail.walsh_exists basis W (Pair.heat_pred p T)
    (Pair.heat_fin (by norm_num : (0:ℝ) < 2) f)
  have he (i : indices) (t : ℝ≥0) : ∀ᵐ ω ∂P,
      inner ℝ (basis i) (M t ω - N t ω) = inner ℝ (basis i) (L t ω) := by
    obtain ⟨p₁,f₁,h₁⟩ := hx.scalarize (basis i)
    obtain ⟨p₂,f₂,h₂⟩ := hy.scalarize (basis i)
    obtain ⟨p₃,f₃,h₃⟩ := hl.scalarize (basis i)
    have h := local_before W (isStoppingTime_const F t) p₁ p₂ p₃ f₁ f₂ f₃ (by
      intro s ω y _
      simp only [Tail.window,heat_sub hn]
      split_ifs <;> simp [inner_sub_right]) t
    filter_upwards [h₁,h₂,h₃,h] with ω h1 h2 h3 hw
    rw [inner_sub_right,h1,h2,h3,← mul_sub,hw le_rfl]
  have e (i : indices) : ∀ᵐ ω ∂P, ∀ t,
      inner ℝ (basis i) (M t ω - N t ω) = inner ℝ (basis i) (L t ω) := by
    filter_upwards [ae_all_iff.mpr (fun j => he i (TopologicalSpace.denseSeq ℝ≥0 j))] with ω hw
    have c : Continuous (fun _ : ℝ≥0 => basis i) := continuous_const
    exact congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
      (c.inner (𝕜:=ℝ) ((hx.2.1 ω).sub (hy.2.1 ω))) (c.inner (𝕜:=ℝ) (hl.2.1 ω)) (funext hw))
  refine ⟨fun t => (hx.1 t).sub (hy.1 t),fun ω => (hx.2.1 ω).sub (hy.2.1 ω),?_⟩
  filter_upwards [ae_all_iff.mpr e,hl.2.2] with ω hw he' i t
  exact (hw i t).trans (he' i t)

def coeff (A : Set ℝ) (ξ γ : ℝ) (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :=
  shifted A ξ γ y (u t ω y)

theorem congr_integral {U V : ℝ≥0 → Ω → ℝ → ℝ}
    {p : PredictableField F U} {l : LocallySquareIntegrable P U}
    {p' : PredictableField F V} {l' : LocallySquareIntegrable P V}
    (W : WhiteNoise P F) (e : U = V) :
    localIntegral W p l = localIntegral W p' l' := by subst V; rfl

theorem white_full (hA : A = univ) (hξ : 0 < ξ)
    (hn : ∀ (y : ℝ) (x : ℝ≥0), 0 ≤ shifted A ξ γ y x)
    (h : WeakCutWhite W (shifted A ξ γ) μ X u) :
    ∃ (p : PredictableField F (coeff A ξ γ u)) (l : LocallySquareIntegrable P (coeff A ξ γ u)),
      ∀ᵐ ω ∂P, ∀ t, massNoise X μ t ω = Real.sqrt 2 * localIntegral W p l t ω := by
  subst A
  let c : SHEClosed.Conditional.Scheme 2 :=
    .regularized ξ hξ univ ordConnected_univ (fun hlt => (lt_irrefl _ hlt).elim)
      (fun _ => rfl)
  let b := SHEClosed.Actual.amplitude c γ u
  have hb (s : ℝ≥0) (ω : Ω) (y : ℝ) :
      (b s ω y : ℝ) = coeff univ ξ γ u s ω y := by
    have hz : 0 ≤ ((u s ω y : ℝ) + ξ) ^ γ - ξ ^ γ := by
      simpa [shifted, max_eq_right (u s ω y).val_nonneg] using hn y (u s ω y)
    calc
      (b s ω y : ℝ) = ((u s ω y : ℝ) + ξ) ^ γ - ξ ^ γ := by
        simp only [b,c,SHEClosed.Actual.amplitude,mem_univ,ite_true]
        exact Real.coe_toNNReal _ hz
      _ = coeff univ ξ γ u s ω y := by
        simp [coeff,shifted,max_eq_right (u s ω y).val_nonneg]
  have eqn : Unified.Local16.ClockRoot.WhiteEquation W c γ μ X u := by
    refine ⟨h.paths,?_⟩
    intro f hf
    obtain ⟨p,l,hd⟩ := h.equation f hf
    have e : testField (shifted univ ξ γ) u f =
        Gaussian.integrand 1 b (fun z => f z.2) := by
      funext s ω y
      simp only [testField,Gaussian.integrand,Real.rpow_one,hb,coeff]
    have p' : PredictableField F (Gaussian.integrand 1 b (fun z => f z.2)) := e ▸ p
    have l' : LocallySquareIntegrable P (Gaussian.integrand 1 b (fun z => f z.2)) := e ▸ l
    rw [congr_integral (p:=p) (l:=l) (p':=p') (l':=l') W e] at hd
    exact ⟨hd.exists.choose_spec.1,l',hd.mono fun _ hw => hw.2⟩
  obtain ⟨p,l,_,hd⟩ := RegularizedBounds.white_identity h.paths
    (Gaussian.root_input W eqn)
  have e : Gaussian.integrand 1 b 1 = coeff univ ξ γ u := by
    funext s ω y
    simp only [Gaussian.integrand,Pi.one_apply,Real.rpow_one,one_mul,hb]
  have p' : PredictableField F (coeff univ ξ γ u) := e ▸ p
  have l' : LocallySquareIntegrable P (coeff univ ξ γ u) := e ▸ l
  refine ⟨p',l',?_⟩
  have et := congr_integral (p:=p) (l:=l) (p':=p') (l':=l') W e
  filter_upwards [hd] with ω hw t
  rw [massNoise,hw t,← et,add_sub_cancel_left]

theorem white_clock (r T : ℝ≥0)
    (px : PredictableField F (coeff A ξ γ u)) (lx : LocallySquareIntegrable P (coeff A ξ γ u))
    (py : PredictableField F (coeff A ξ γ v)) (ly : LocallySquareIntegrable P (coeff A ξ γ v))
    (p : Tail.Pred F (H A ξ γ u v)) :
    ∀ᵐ ω ∂P, Tail.clock 2 r T (H A ξ γ u v) ω ≠ ∞ := by
  apply Tail.clock_window_finite _ r
  have aux {G : ℝ≥0 → Ω → ℝ → ℝ} (pg : PredictableField F G)
      (lg : LocallySquareIntegrable P G) :
      ∀ᵐ ω ∂P, MemLp (Lip.slice G ω) 2 (Clock.spaceTime T) := by
    filter_upwards [lg T] with ω hw
    apply (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
    rw [Lip.norm_energy pg]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hw
  filter_upwards [aux px lx,aux py ly] with ω hx hy
  have hs : MemLp (Lip.slice (H A ξ γ u v) ω) 2 (Clock.spaceTime T) := hx.sub hy
  have h := hs.eLpNorm_lt_top
  rw [Lip.norm_energy (show PredictableField F (H A ξ γ u v) from p)] at h
  have hf : pathEnergy (H A ξ γ u v) T ω ≠ ∞ := by
    intro he
    rw [he,ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact lt_irrefl _ h
  simpa only [Tail.clock,pathEnergy,spatialEnergy,NNReal.coe_zero,ENNReal.rpow_ofNat,eNorm_pow]
    using hf

theorem white_mass {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ ℝ}
    {p : Tail.Pred F (H A ξ γ u v)}
    {f : ∀ᵐ ω ∂P, Tail.clock 2 r T (H A ξ γ u v) ω ≠ ∞}
    {px : PredictableField F (coeff A ξ γ u)} {lx : LocallySquareIntegrable P (coeff A ξ γ u)}
    {py : PredictableField F (coeff A ξ γ v)} {ly : LocallySquareIntegrable P (coeff A ξ γ v)}
    (cx : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (cy : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (ex : ∀ᵐ ω ∂P, ∀ t, massNoise X μ t ω = Real.sqrt 2 * localIntegral W px lx t ω)
    (ey : ∀ᵐ ω ∂P, ∀ t, massNoise Y ν t ω = Real.sqrt 2 * localIntegral W py ly t ω)
    (j : Tail.Walsh W b p f J) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc r T, J t ω = massDifference X Y ω t - massDifference X Y ω r := by
  let τ : Ω → ℝ≥0 := fun _ => r
  have hs : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)) := isStoppingTime_const F r
  have ax := Gaussian.local_after W hs px lx
  have ay := Gaussian.local_after W hs py ly
  obtain ⟨pj,fj,ej⟩ := j.scalarize (1:ℝ)
  have h (t : ℝ≥0) := local_before W (isStoppingTime_const F T)
    (Gaussian.after_pred hs px) (Gaussian.after_pred hs py) pj
    (Gaussian.after_local τ lx) (Gaussian.after_local τ ly) fj (by
      intro s ω y hle
      have hst : s ≤ T := WithTop.coe_le_coe.mp hle
      by_cases hsr : r < s <;>
        simp [Real.inner_apply,Tail.window,Gaussian.after,τ,H,regularGap,coeff,hsr,hst]) t
  have hi : ∀ᵐ ω ∂P, ∀ t, J (min t T) ω =
      massDifference X Y ω (min t T) - massDifference X Y ω (min (min t T) r) := by
    have e (t : ℝ≥0) : ∀ᵐ ω ∂P, J (min t T) ω =
        massDifference X Y ω (min t T) - massDifference X Y ω (min (min t T) r) := by
      filter_upwards [ej,h (min t T),ax,ay,ex,ey] with ω hj he hx hy h₁ h₂
      have hl := he (WithTop.coe_le_coe.mpr (min_le_right ..))
      have e' := hj (min t T)
      rw [Real.inner_apply,one_mul,← hl,hx,hy,mul_sub,mul_sub,mul_sub,← h₁,← h₁,← h₂,← h₂] at e'
      simp only [τ,massNoise] at e'
      unfold massDifference
      rw [e']
      ring
    filter_upwards [ae_all_iff.mpr (fun i => e (TopologicalSpace.denseSeq ℝ≥0 i)),
      cx,cy] with ω he hx hy
    have c := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass (Ω:=ℝ))
    have cm : Continuous (massDifference X Y ω) := (c.comp hx).sub (c.comp hy)
    have ht : Continuous (fun t : ℝ≥0 => min t T) := continuous_id.min continuous_const
    exact congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer
      ((j.2.1 ω).comp ht)
      ((cm.comp ht).sub (cm.comp (ht.min (continuous_const (y:=r))))) (funext he))
  filter_upwards [hi] with ω hw t ht
  simpa only [min_eq_left ht.2,min_eq_right ht.1] using hw t

theorem white (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hq : 1 < q) (_hqa : q < 2)
    (hr : r ≤ 2) (hA : A = univ) (hm : MeasurableSet A) (hξ : 0 < ξ)
    (hx : WeakCutWhite W (shifted A ξ γ) μ X u)
    (hy : WeakCutWhite W (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (B : ℝ) (_hB : 1 ≤ B) :
    let L := bound 2 γ q B (Pair.whiteK q)
    L ≠ ∞ ∧ ∀ᵐ ω ∂P, massDifference X Y ω r ≤ B →
      condLExp (F r) P (WeakCut.target X Y r q) ω ≤ L := by
  have hn := positive A hξ (by linarith) hg'.le
  have p := pred hm hx.paths.predictable hy.paths.predictable ξ γ
  obtain ⟨px,lx,ex⟩ := white_full hA hξ hn hx
  obtain ⟨py,ly,ey⟩ := white_full hA hξ hn hy
  have f := white_clock r 2 px lx py ly p
  obtain ⟨s,hs,⟨c⟩⟩ := Tail.basis_exists ℝ
  letI : Countable s := hs.to_subtype
  obtain ⟨J,hJ⟩ := Tail.walsh_exists c W p f
  obtain ⟨M,hM,em⟩ := white_restart hm hn hx r 2
  obtain ⟨N,hN,en⟩ := white_restart hm hn hy r 2
  have hK : Pair.whiteK q ≠ ∞ := ENNReal.ofReal_ne_top
  exact ⟨bound_ne (by norm_num) le_rfl hg hg' (zero_lt_one.trans hq) B hK,
    transfer (by norm_num) le_rfl hg hg' hq hK hr hξ hx.paths hy.paths ho f
      (white_mass (hx.paths.gaussian rfl) (hy.paths.gaussian rfl) ex ey hJ) em en
      (Pair.white_maximal hq.le hJ (white_sub hn hM hN p f)) B⟩

end SHEUnified.Group11.WeakCutActual

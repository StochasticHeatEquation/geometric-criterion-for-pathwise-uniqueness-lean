import Unified.ResolveRate
import Unified.ResolveGenerator

/-! A maximum argument for discounted occupation laws. It uses right
derivatives at positive variances only. The derivative bound can be singular
at variance zero, which is why the heat parameter is the standard deviation. -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve

private theorem end_le_start {Z : ℝ → ℝ} (hc : Continuous Z)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∃ d, HasDerivWithinAt Z d (Ici x) x ∧ d ≤ 0) :
    Z 1 ≤ Z 0 := by
  choose! d hd using hd
  refine ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x:=0)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with s hs hs'
  have hs0 : 0 < s := hs
  have hs1 : s < 1 := hs'
  have hh := fun x (hx : x ∈ Ico s 1) => hd x ⟨hs0.trans_le hx.1,hx.2⟩
  exact image_le_of_deriv_right_le_deriv_boundary (f':=d) (a:=s) (b:=1) hc.continuousOn
    (fun x hx => (hh x hx).1) (B:=fun _ => Z s) (B':=fun _ => 0)
    le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun x hx => (hh x hx).2) (right_mem_Icc.mpr hs1.le)

theorem deficit {G : ℝ → ℝ} {M κ δ : ℝ} (hδ : 0 ≤ δ) (hc : Continuous G)
    (hg : ∀ x, 0 ≤ G x) (hm : 0 ≤ M) (hk : 0 ≤ κ)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∃ d, HasDerivWithinAt G d (Ici x) x ∧
      d ≤ M*G x - 2*x*κ + 2*δ) :
    exp (-M)*κ - 2*δ ≤ G 0 := by
  let Z := fun x => exp (-M*x)*(G x + κ*x^2) - 2*δ*x
  have hZ : Continuous Z := by unfold Z; fun_prop
  have he : Z 1 ≤ Z 0 := by
    apply end_le_start hZ
    intro x hx
    obtain ⟨d,h,hle⟩ := hd x hx
    have ha := ((hasDerivAt_id' x).const_mul (-M)).exp
    have hb := ((hasDerivAt_id' x).pow 2).const_mul κ
    have hd' := ((hasDerivAt_id' x).const_mul (2*δ)).hasDerivWithinAt (s:=Ici x)
    have hel := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm hx.1.le))
    refine ⟨_,(ha.hasDerivWithinAt.mul (h.add hb.hasDerivWithinAt)).sub hd',?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hel hδ, mul_le_mul_of_nonneg_left hle (exp_pos (-(M*x))).le,
      mul_nonneg (mul_nonneg (exp_pos (-(M*x))).le hm) (mul_nonneg hk (sq_nonneg x))]
  simp only [Z,mul_one,one_pow,mul_zero,exp_zero,one_mul,
    zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,sub_zero] at he
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hg 1)) (exp_pos _).le) le_rfl).trans he

variable {P Q I V W : Law} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsProbabilityMeasure V] [IsProbabilityMeasure W]
    {a j q C η S l E : ℝ}

theorem level_bound (hη : 0 ≤ η) (f : Probe) :
    level P Q η f ≤ P.real univ - η*f.mass :=
  sub_le_sub ((sub_le_self _ (f.result_bounds Q).1).trans (f.result_bounds P).2)
    (penalty_lower hη f.mass_nonneg)

theorem level_cont (P Q : Law) [IsFiniteMeasure P] [IsFiniteMeasure Q] (η : ℝ)
    (f : Probe) : Continuous (fun x => level P Q η (f.smooth x)) := by
  simp only [level,diff,Probe.mass_smooth]
  exact ((f.smooth_result_cont P).sub (f.smooth_result_cont Q)).sub continuous_const

omit [IsFiniteMeasure P] [IsFiniteMeasure Q] in
theorem slope_bound {J : Law} (hP : Generator P I V a j l E) (hQ : Generator Q J W a j l E)
    (hη : 0 ≤ η) (hl : 0 ≤ l) (hE : 0 ≤ E) (hs : ∀ r, level P Q η r ≤ S)
    (f : Probe) {A w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) {k : Probe}
    (hk : ∀ x, k.f x = (f.smooth w).f x ^ a)
    (hr : 2*w * (rate P (f.smooth w) k j - rate Q (f.smooth w) k j) ≤
      A * (S-level P Q η (f.smooth w))) :
    ∃ d, HasDerivWithinAt (fun x => S-level P Q η (f.smooth x)) d (Ici w) w ∧
      d ≤ (A+2*l)*(S-level P Q η (f.smooth w)) - 2*w*(l*S-E) +
        2*w*((f.smooth w).result I - (f.smooth w).result J) := by
  let g := f.smooth w
  have hd := (((hP f w hw k hk).sub (hQ f w hw k hk)).sub_const
    (penalty η f.mass)).const_sub S
  simp only [level,diff,Probe.mass_smooth]
  refine ⟨_,hd,?_⟩
  have hp : 0 ≤ penalty η g.mass := (mul_nonneg hη g.mass_nonneg).trans
    (penalty_lower hη g.mass_nonneg)
  have hb : g.result W - g.result V ≤ 1 := by
    have ht := (g.result_bounds W).2
    simp only [probReal_univ] at ht
    exact (sub_le_self _ (g.result_bounds V).1).trans ht
  have ht := mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_nonneg zero_le_two hw.1.le) hE)
  have hq := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hw.1.le) hl) hp
  have hz := mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hw.2.le)) (sub_nonneg.mpr (hs g))
  unfold g at *
  simp only [level,diff,Probe.mass_smooth] at *
  linarith only [ht,hq,hz,hr]


private theorem penalized (hP : Generator P I V a j l E) (hQ : Generator Q I W a j l E)
    (hP' : Envelope P q C) (hQ' : Envelope Q q C) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hj : 1 ≤ j) (hq : j < q) (hq' : q ≤ 2)
    (hl : 0 < l) (hE : 0 ≤ E) (hη : 0 < η) (f : Probe) :
    level P Q η f ≤ E/l := by
  let S := sSup (range (level P Q η))
  have hb : BddAbove (range (level P Q η)) := by
    refine ⟨P.real univ,?_⟩
    rintro _ ⟨g,rfl⟩
    exact (level_bound hη.le g).trans (sub_le_self _ (mul_nonneg hη.le g.mass_nonneg))
  have hs (g) : level P Q η g ≤ S := le_csSup hb (mem_range_self g)
  refine (hs f).trans ?_
  rw [le_div_iff₀ hl,mul_comm]
  by_contra! h
  have hk : 0 < l*S-E := sub_pos.mpr h
  have hp : 0 < S := pos_of_mul_pos_right (hE.trans_lt h) hl.le
  let L := P.real univ / η
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨A,hA,hb'⟩ := uniform_rate hP' hQ' hη hs ha ha' hj hq hq' hL
  have hmax : S ≤ max 0 (S-exp (-(A+2*l))*(l*S-E)) := by
    apply csSup_le ⟨_,mem_range_self f⟩
    rintro _ ⟨g,rfl⟩
    rcases le_total (level P Q η g) 0 with h0 | h0
    · exact h0.trans (le_max_left ..)
    have hg : g.mass ≤ L := by
      rw [show L = _ from rfl,le_div_iff₀ hη,mul_comm]
      exact sub_nonneg.mp (h0.trans (level_bound hη.le g))
    have hgap := deficit (le_refl 0) (G:=fun w => S-level P Q η (g.smooth w))
      (continuous_const.sub (level_cont P Q η g)) (fun x => sub_nonneg.mpr (hs _))
      (show 0 ≤ A+2*l by positivity) hk.le (fun w hw => by
        obtain ⟨k,hk'⟩ := (g.smooth w).pow_exists ha
        simpa only [sub_self,mul_zero,add_zero] using slope_bound hP hQ hη.le hl.le hE hs g hw hk' (hb' g hg w hw k hk'))
    simp only [level,diff,Probe.mass_smooth,Probe.result_smooth_zero,mul_zero,sub_zero] at hgap
    exact (le_sub_comm.mp hgap).trans (le_max_right ..)
  exact (max_lt hp (sub_lt_self _ (mul_pos (exp_pos _) hk))).not_ge hmax

theorem Generator.upper (hP : Generator P I V a j l E) (hQ : Generator Q I W a j l E)
    (hP' : Envelope P q C) (hQ' : Envelope Q q C) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hj : 1 ≤ j) (hq : j < q) (hq' : q ≤ 2)
    (hl : 0 < l) (hE : 0 ≤ E) (f : Probe) :
    f.result P - f.result Q ≤ E/l := by
  have hc : Continuous (fun z => level P Q z f) := by
    unfold level penalty
    fun_prop
  have hd := le_of_tendsto (hc.continuousWithinAt (s:=Ioi 0) (x:=0))
    (eventually_mem_nhdsWithin.mono (fun _ hz =>
      penalized hP hQ hP' hQ' ha ha' hj hq hq' hl hE hz f))
  simpa only [level,diff,penalty,zero_mul,sub_zero] using hd

omit [IsFiniteMeasure P] in
theorem Envelope.enlarge (h : Envelope P q C) {D : ℝ} (hle : C ≤ D) :
    Envelope P q D :=
  ⟨h.reg,h.nonneg.trans hle,h.control.mono fun _ hr => ⟨hr.1,hr.2.trans hle⟩⟩

theorem Generator.compare (hP : Generator P I V a j l E) (hQ : Generator Q I W a j l E)
    (hP' : Envelope P q C) {D : ℝ} (hQ' : Envelope Q q D) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hj : 1 ≤ j) (hq : j < q) (hq' : q ≤ 2)
    (hl : 0 < l) (hE : 0 ≤ E) (f : Probe) :
    |f.result P - f.result Q| ≤ E/l := by
  have hu := hP'.enlarge (le_max_left C D)
  have hv := hQ'.enlarge (le_max_right C D)
  rw [abs_sub_le_iff]
  exact ⟨hP.upper hQ hu hv ha ha' hj hq hq' hl hE f,
    hQ.upper hP hv hu ha ha' hj hq hq' hl hE f⟩

end Unified.Resolve

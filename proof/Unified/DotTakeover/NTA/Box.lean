import Unified.DotTakeover.NTA.Calculus

/-! On a fixed square, first approximate D₁²D₂²F. At each integration
put back the exact trace on the corresponding axis. Only the error is
estimated via the mean value theorem. No global bound on high derivatives
is needed. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Unified.NTA

variable {F G P : Field2} {R e : ℝ}

private theorem primitive {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∃ U : ℝ → ℝ, ContDiff ℝ ∞ U ∧ U 0 = 0 ∧ deriv U = u := by
  let U := fun t => ∫ s in (0:ℝ)..t, u s
  have hd (t) : HasDerivAt U (u t) t :=
    intervalIntegral.integral_hasDerivAt_right (hu.continuous.intervalIntegrable 0 t)
      hu.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuous.continuousAt
  have he : deriv U = u := funext fun t => (hd t).deriv
  refine ⟨U, contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩,
    by simp [U], he⟩
  rwa [he]

private theorem primitive_split (a : Bool) (hp : Split P) :
    ∃ G, Split G ∧ D a G = P ∧ ∀ p, G (line a p 0) = 0 := by
  induction hp with
  | pure u v hu hv =>
    cases a
    · obtain ⟨U,hU,h₀,hD⟩ := primitive hu
      refine ⟨_, .pure U v hU hv, ?_, fun p => ?_⟩
      · rw [D_ten_x hU hv, hD]
      · simp [line, ten, h₀]
    · obtain ⟨V,hV,h₀,hD⟩ := primitive hv
      refine ⟨_, .pure u V hu hV, ?_, fun p => ?_⟩
      · rw [D_ten_y hu hV, hD]
      · simp [line, ten, h₀]
  | add _ _ ih ik =>
    obtain ⟨G,hG,hg,eg⟩ := ih
    obtain ⟨H,hH,hh,eh⟩ := ik
    refine ⟨_, .add hG hH, ?_, fun p => ?_⟩
    · rw [D_add a hG.smooth hH.smooth, hg, hh]
    · simp only [eg, eh, add_zero]

private theorem trace_split (a : Bool) (hF : ContDiff ℝ ∞ F) :
    Split (fun p => F (line a p 0)) ∧ D a (fun p => F (line a p 0)) = fun _ => 0 := by
  cases a
  · have hv : ContDiff ℝ ∞ (fun y : ℝ => F (0,y)) :=
      hF.comp ((contDiff_const (c := (0:ℝ))).prodMk contDiff_id)
    have hs := split_snd hv
    refine ⟨hs, ?_⟩
    change D false (fun p : Plane => F (0,p.2)) = _
    funext p
    rcases p with ⟨x,y⟩
    rw [D_x hs.smooth x y]
    exact (hasDerivAt_const x (F (0,y))).deriv
  · have hu : ContDiff ℝ ∞ (fun x : ℝ => F (x,0)) :=
      hF.comp (contDiff_id.prodMk (contDiff_const (c := (0:ℝ))))
    have hs := split_fst hu
    refine ⟨hs, ?_⟩
    change D true (fun p : Plane => F (p.1,0)) = _
    funext p
    rcases p with ⟨x,y⟩
    rw [D_y hs.smooth x y]
    exact (hasDerivAt_const y (F (x,0))).deriv

private theorem lift_axis (a : Bool) (hF : ContDiff ℝ ∞ F) (hp : Split P) :
    ∃ G, Split G ∧ D a G = P ∧ ∀ p, G (line a p 0) = F (line a p 0) := by
  obtain ⟨H,hH,hD,h₀⟩ := primitive_split a hp
  obtain ⟨hk,hk'⟩ := trace_split a hF
  refine ⟨_, .add hH hk, ?_, fun p => ?_⟩
  · rw [D_add a hH.smooth hk.smooth, hD, hk']
    funext p
    exact add_zero _
  · rw [h₀, zero_add]
    cases a <;> rfl

theorem Near.mono {d : ℝ} (h : Near R e G F) (hed : e ≤ d) : Near R d G F :=
  fun p hp => (h p hp).trans hed

private theorem primitive_near (a : Bool) (hR : 1 ≤ R) (he : 0 ≤ e)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hz : ∀ p, G (line a p 0) = F (line a p 0))
    (hd : Near R e (D a G) (D a F)) : Near R (e*R) G F := by
  intro p hp
  have hx : coord a p ∈ Icc (-R) R := by
    cases a
    · exact hp.1
    · exact hp.2
  have hline (t : ℝ) (ht : t ∈ Icc (-R) R) : line a p t ∈ box R := by
    cases a
    · exact ⟨ht,hp.2⟩
    · exact ⟨hp.1,ht⟩
  have h0 : (0:ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hf (t : ℝ) := (D_line a hG p t).sub (D_line a hF p t)
  have hl := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => (Real.norm_eq_abs _).le.trans (hd _ (hline t ht))) h0 hx
  have hlen : ‖coord a p - 0‖ ≤ R := by
    rw [sub_zero, Real.norm_eq_abs]
    exact abs_le.mpr hx
  simpa only [Pi.sub_apply, Real.norm_eq_abs, line_self, hz p, sub_self, sub_zero]
    using hl.trans (mul_le_mul_of_nonneg_left hlen he)

/-- Equality on y=0 differentiates in the tangential direction. -/
private theorem trace_D (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hz : ∀ p, G (line true p 0) = F (line true p 0)) :
    ∀ p, D false G (line true p 0) = D false F (line true p 0) := by
  have hax : (fun x => G (x,0)) = fun x => F (x,0) :=
    funext fun x => hz (x,0)
  intro p
  change D false G (p.1,0) = D false F (p.1,0)
  rw [D_x hG, D_x hF, hax]

private structure Row (R e : ℝ) (G F : Field2) : Prop where
  val : Near R e G F
  dx : Near R e (D false G) (D false F)
  dxx : Near R e (D false (D false G)) (D false (D false F))

private theorem row_lift (hR : 1 ≤ R) (he : 0 ≤ e) (hF : ContDiff ℝ ∞ F)
    (hp : Split P) (hh : Row R e P (D true F)) :
    ∃ G, Split G ∧ D true G = P ∧ Row R (e*R) G F := by
  obtain ⟨G,hG,hD,hz⟩ := lift_axis true hF hp
  have hg := hG.smooth
  have hx := smooth_D false hF
  have hy := smooth_D false hg
  have hz' := trace_D hF hg hz
  have hz'' := trace_D hx hy hz'
  refine ⟨G,hG,hD, primitive_near true hR he hF hg hz ?_,
    primitive_near true hR he hx hy hz' ?_,
    primitive_near true hR he (smooth_D false hx) (smooth_D false hy) hz'' ?_⟩
  · rw [hD]
    exact hh.val
  · rw [D_comm true false hg, D_comm true false hF, hD]
    exact hh.dx
  · rw [D_comm true false hy, D_comm true false hx,
      D_comm true false hg, D_comm true false hF, hD]
    exact hh.dxx

/-- All ordered pairs of physical partial derivatives, including both
orders of the mixed partial. -/
structure Jet (rel : Field2 → Field2 → Prop) (G F : Field2) : Prop where
  val : rel G F
  first : ∀ a, rel (D a G) (D a F)
  second : ∀ a b, rel (D a (D b G)) (D a (D b F))

private theorem row_start (hR : 1 ≤ R) (he : 0 < e) (hF : ContDiff ℝ ∞ F) :
    ∃ G, Split G ∧ Row R (e*R*R) G F := by
  have hx := smooth_D false hF
  obtain ⟨H,hH,h₀⟩ := split_uniform (smooth_D false hx) R he
  obtain ⟨P,hp,hP,hpz⟩ := lift_axis false hx hH
  obtain ⟨G,hg,hG,hgz⟩ := lift_axis false hF hp
  have h₁ : Near R (e*R) P (D false F) :=
    primitive_near false hR he.le hx hp.smooth hpz (by rw [hP]; exact h₀)
  have hₑ : e ≤ e*R := le_mul_of_one_le_right he.le hR
  have hₑ' := le_mul_of_one_le_right (he.le.trans hₑ) hR
  refine ⟨G, hg, primitive_near false hR (he.le.trans hₑ) hF hg.smooth hgz ?_, ?_, ?_⟩
  · rw [hG]
    exact h₁
  · rw [hG]
    exact h₁.mono hₑ'
  · rw [hG,hP]
    exact h₀.mono (hₑ.trans hₑ')

theorem box_approximation (hF : ContDiff ℝ ∞ F) (hR : 1 ≤ R) (he : 0 < e) :
    ∃ G, Split G ∧ Jet (Near R e) G F := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  let η := e / R^4
  have hη : 0 < η := by unfold η; positivity
  have h₁ : 0 ≤ η*R*R := by positivity
  have h₂ : 0 ≤ η*R*R*R := by positivity
  have ha : η*R*R ≤ η*R*R*R := le_mul_of_one_le_right h₁ hR
  have hb : η*R*R*R ≤ η*R*R*R*R := le_mul_of_one_le_right h₂ hR
  have eq : η*R*R*R*R = e := by unfold η; field_simp
  have hy := smooth_D true hF
  obtain ⟨H,hH,h₀⟩ := row_start hR hη (smooth_D true hy)
  obtain ⟨P,hp,hP,h₃⟩ := row_lift hR h₁ hy hH h₀
  obtain ⟨G,hg,hG,h₄⟩ := row_lift hR h₂ hF hp h₃
  rw [eq] at h₄ hb
  refine ⟨G,hg,h₄.val, ?_, ?_⟩
  · intro a
    cases a
    · exact h₄.dx
    · rw [hG]
      exact h₃.val.mono hb
  · intro a b
    cases a <;> cases b
    · exact h₄.dxx
    · rw [hG]
      exact h₃.dx.mono hb
    · rw [D_comm true false hg.smooth, D_comm true false hF, hG]
      exact h₃.dx.mono hb
    · rw [hG,hP]
      exact h₀.val.mono (ha.trans hb)

end Unified.NTA

import UltimateL_WoodinSteelTwoWindowWitness

/-! # The two local charts calculate the same rooted-code coordinates

The collapse of the actual natural square, including its graph, belongs
to the chart's hereditary budget. Transport a bounded statement about
this square through the chart, rather than falsely treating global ordinal
pairing as bounded. No KP or ordinal correctness on the chart is assumed. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v z u' v'
variable {K : Structure.{u}} {M : Structure.{v}} {V : Structure.{z}}
variable {L : Structure.{u'}} {N : Structure.{v'}}

variable (kp : M.Models KP) in
private set_predicate WindowIndexPacket / windowIndex_m (w f g P J) in M using kp, kp.1 satisfies windowIndex_sat :=
  ⟪omega0_sat_l(w) ∧ Oc_square_d(w,P,w,J) ∧ Fn0_d(w,w,f) ∧ Fn0_d(w,w,g) ∧
    ∀ k ∈ w, ∀ i ∈ w, ∀ j ∈ w, rd_entry0_sat_l(k,i,f) → rd_entry0_sat_l(k,j,g) →
      Kq_pair_d(P,J,i,j,k)⟫

private theorem windowIndex_delta {n} (w f g P J : Term n) : (windowIndex_m w f g P J).IsDelta0 :=
  .conj (omega0_delta_l _) (.conj (oc_square_delta_l ..) (.conj (fn0_delta_l ..)
    (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (kq_pair_delta_l ..)))))))))

/-- Uniqueness against the *ambient* fixed ω and its two canonical
decoder coordinates. They need neither be chosen jointly nor pre-aligned. -/
theorem steel_window_index_standard (a : SteelHCWindow K M V) (Z : V.Models ZF)
    {Ω F G : V.Domain} (hw : V.IsOmega Ω) (index : Kc_index_d (kp_pair_l (ZF.modelsKP Z)) Ω F G) :
    a.out.map a.w = Ω ∧ a.out.map a.f = F ∧ a.out.map a.g = G := by
  let i := a.inside
  let o := a.out
  let sm := a.model
  obtain ⟨P,J,prod,sq⟩ := kc_natural_square_l sm a.numbers
  have wh := ZF.h_ordinal_l (kp_pair_l (ZF.modelsKP sm)) sm a.lim a.hereditary a.above
  have ph := ZF.h_product_limit_l sm a.numbers a.lim a.above a.hereditary wh wh prod
  have jh := kq_function_hmem_l sm a.numbers a.lim a.above a.hereditary ph wh
    (fn0_function_l (ZF.modelsKP sm) sq.2.2.2.1)
  obtain ⟨p,_,rfl⟩ := (i.full a.budget P).mp ph
  obtain ⟨j,_,rfl⟩ := (i.full a.budget J).mp jh
  have cert : WindowIndexPacket (i.map a.w) (i.map a.f) (i.map a.g) (i.map p) (i.map j) :=
    ⟨(omega0_iff_l (ZF.models_kpi_l sm) a.numbers).mpr rfl,sq,a.index.fst,a.index.snd,
      fun k kw x _ y _ kx ky => (sq.codes_l sm x y k).mp ⟨((a.index.read k x y).mp ⟨kx,ky⟩).2.2,kw⟩⟩
  let ρ : Env K 5 := ⟨fun n => [a.w,a.f,a.g,p,j].get n,fun _ => a.w⟩
  let t : Fin 5 → Term 5 := .bound
  have delta := windowIndex_delta (t 0) (t 1) (t 2) (t 3) (t 4)
  have outward := (delta0_image_l i.map i.inj i.full delta ρ).symm.trans
    (delta0_image_l o.map o.inj o.full delta ρ)
  have top : WindowIndexPacket (o.map a.w) (o.map a.f) (o.map a.g) (o.map p) (o.map j) :=
    (windowIndex_sat (ZF.modelsKP Z) (image_env_l o.map ρ) (t 0) (t 1) (t 2) (t 3) (t 4)).mp
      (outward.mp ((windowIndex_sat (ZF.modelsKP sm) (image_env_l i.map ρ) (t 0) (t 1) (t 2) (t 3) (t 4)).mpr cert))
  obtain ⟨nat,square,ff,gg,rule⟩ := top
  have wEq := (omega0_iff_l (ZF.models_kpi_l Z) hw).mp nat
  subst Ω
  have agree (k : V.Domain) (kw : V.mem k (o.map a.w)) :
      ∃ x y, Rd_entry_d k x (o.map a.f) ∧ Rd_entry_d k x F ∧ Rd_entry_d k y (o.map a.g) ∧ Rd_entry_d k y G := by
    obtain ⟨x,xw,kx⟩ := ff.2.1 k kw
    obtain ⟨y,yw,ky⟩ := gg.2.1 k kw
    have code := ((square.codes_l Z x y k).mpr (rule k kw x xw y yw kx ky)).1
    have same := (index.read k x y).mpr ⟨xw,yw,code⟩
    exact ⟨x,y,kx,same.1,ky,same.2⟩
  refine ⟨rfl,ff.ext_l Z.1 index.fst ?_,gg.ext_l Z.1 index.snd ?_⟩
  · intro k kw
    obtain ⟨x,_,kx,kF,_,_⟩ := agree k kw
    exact ⟨x,kx,kF⟩
  · intro k kw
    obtain ⟨_,y,_,_,ky,kG⟩ := agree k kw
    exact ⟨y,ky,kG⟩

private theorem cutEmpty (a : SteelHCWindow K M V) : ∀ x, ¬ V.mem x (a.out.map a.zero) := by
  intro x hx
  obtain ⟨y,hy,_⟩ := (a.out.full _ _).mp hx
  exact a.empty (a.inside.map y) (a.inside.mem.mpr hy)

/-- All four coding parameters have equal images, even before the
real sets have been compared, on possibly non-admissible windows. -/
theorem steel_window_coordinates_eq (a : SteelHCWindow K M V) (b : SteelHCWindow L N V)
    (Z : V.Models ZF) : a.out.map a.w = b.out.map b.w ∧ a.out.map a.zero = b.out.map b.zero ∧
      a.out.map a.f = b.out.map b.f ∧ a.out.map a.g = b.out.map b.g := by
  obtain ⟨Ω,hw⟩ := ZF.exists_omega Z
  obtain ⟨F,G,hfg⟩ := kc_index_exists_l Z hw
  obtain ⟨aw,af,ag⟩ := steel_window_index_standard a Z hw hfg
  obtain ⟨bw,bf,bg⟩ := steel_window_index_standard b Z hw hfg
  exact ⟨aw.trans bw.symm,Z.1.eq_of_same_members _ _ (fun x => iff_of_false (cutEmpty a x) (cutEmpty b x)),
    af.trans bf.symm,ag.trans bg.symm⟩

/-- For native two-predicate HC truth, equality of actual reals is now
the only agreement required beyond the displayed predicates and tuple. -/
theorem steel_hc_truth_from_same_real_set (a : SteelHCWindow K M V) (b : SteelHCWindow L N V)
    (Z : V.Models ZF) (wf : WellFounded V.mem) (rs : a.out.map a.R = b.out.map b.R)
    {A B : K.Domain} {A' B' : L.Domain} (p : a.out.map A = b.out.map A') (q : a.out.map B = b.out.map B')
    {n : Nat} (φ : HcTwoFormula n) (xs : Fin n → K.Domain) (ys : Fin n → L.Domain)
    (same : ∀ i, a.out.map (xs i) = b.out.map (ys i)) :
    φ.truth (Kh_counted_d (a.inside.map a.w)) (a.inside.map A) (a.inside.map B) (a.inside.map ∘ xs) ↔
      φ.truth (Kh_counted_d (b.inside.map b.w)) (b.inside.map A') (b.inside.map B') (b.inside.map ∘ ys) := by
  obtain ⟨w,z,f,g⟩ := steel_window_coordinates_eq a b Z
  exact steel_two_window_hc_truth a b Z.1 wf w z f g rs p q φ xs ys same

#print axioms steel_window_index_standard
#print axioms steel_window_coordinates_eq
#print axioms steel_hc_truth_from_same_real_set
end UltimateL.Intro.WeakCollapse

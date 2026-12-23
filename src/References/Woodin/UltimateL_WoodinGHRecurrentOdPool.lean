import UltimateL_WoodinGHFixedPoolTest

/-! Under a thin indexed gap, one literal countable set of reals is
the whole native OD-real pool for cofinally extendible replies. The
pool and its non-OD member are fixed before either HC challenge. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R x i O y D B C p : M.Domain}

def GhLiteralPoolIn (B i y D : M.Domain) : Prop :=
  ∃ (ib : M.mem i B) (db : M.mem D B),
    let N := rt_model_l B ⟨⟨D,db⟩⟩
    Formula.satisfies (⟨fun _ => ⟨D,db⟩,fun _ => ⟨i,ib⟩⟩ : Env N 1) (ghCountedOdPool_m .newest) ∧
    M.mem y D ∧ GhMovePoint (M:=M) ghOrdinalOnly B i y


include Z in
theorem gh_pool_real_subset (real : Baire_d J w R) (tb : M.TransitiveSet B)
    (atB : GhLiteralPoolIn (M:=M) B i y D) : M.MemberSubset D R := by
  obtain ⟨ib,db,stamp,_,_⟩ := atB
  let ne : Nonempty {z // M.mem z B} := ⟨⟨D,db⟩⟩
  let N := rt_model_l B ne
  let ρ : Env N 1 := ⟨fun _ => ⟨D,db⟩,fun _ => ⟨i,ib⟩⟩
  change Formula.satisfies ρ (ghCountedOdPool_m .newest) at stamp
  simp only [ghCountedOdPool_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff] at stamp
  obtain ⟨u,omega,_,read⟩ := stamp
  have wu := (omega0_iff_l (ZF.models_kpi_l Z) real.1).mp ((omega0_sat_l Z.1 _ _).mp
    ((rt_model_delta_l tb ne (omega0_delta_l .newest) (ρ.push u)).mp omega))
  intro z zd
  let t : N.Domain := ⟨z,tb D db z zd⟩
  have fn := ((read t).mp zd).1
  have ext := (fn0_sat_l Z.1 _ _ _ _).mp
    ((rt_model_delta_l tb ne (fn0_delta_l ..) ((ρ.push u).push t)).mp fn)
  change Fn0_d u.val u.val z at ext
  change u.val = w at wu
  exact (real.2 z).mpr (fn0_function_l K (wu ▸ ext))

include Z in
theorem gh_pool_unpack (tb : M.TransitiveSet B) (k : KPair_d M p y D)
    (point : GhMovePoint (M:=M) ghPoolStamp B i p) : GhLiteralPoolIn (M:=M) B i y D := by
  obtain ⟨ib,pb,ok⟩ := point
  let ne : Nonempty {z // M.mem z B} := ⟨⟨p,pb⟩⟩
  let N := rt_model_l B ne
  let ci : N.Domain := ⟨i,ib⟩
  let cp : N.Domain := ⟨p,pb⟩
  obtain ⟨t,d,pair,td,pool,only⟩ := (gh_pool_stamp_read (rt_model_ext_l Z.1 tb ne) ci cp).mp ok
  let ρ := (ghPairEnv cp t).push d
  have localPair := (kpair0_sat_l (rt_model_ext_l Z.1 tb ne) ρ (.bound 2) (.bound 1) .newest).mpr pair
  have ambient := (kpair0_sat_l Z.1 _ _ _ _).mp
    ((rt_model_delta_l tb ne (kpair0_delta_l ..) ρ).mp localPair)
  have eq := J.injective (show KPair_d M p t.val d.val from ambient) k
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨ib,d.property,pool,td,ib,t.property,only⟩

def GhRecurrentOdPool (w i y D : M.Domain) : Prop :=
  ∀ a, Kh_counted_d w a → ∃ B, Kh_counted_d w B ∧ M.TransitiveSet B ∧ M.mem a B ∧
    GhLiteralPoolIn (M:=M) B i y D ∧ ∀ b, Kh_counted_d w b →
      ∃ C f p, Kh_counted_d w C ∧ Kh_counted_d w f ∧ KPair_d M p y D ∧
        GhEchoArrow Z true w p a B i b C i f ∧ GhLiteralPoolIn (M:=M) C i y D

include Z in
theorem gh_pool_from_trial (hw : M.IsOmega w) (pair : KPair_d M p y D)
    (trial : GhEchoTrial Z ghPoolStamp true w p i) : GhRecurrentOdPool Z w i y D := by
  intro a ah
  obtain ⟨B,r,bh,⟨tb,ab,_,_,mark,read⟩,more⟩ := trial a ah
  change r = i at mark
  subst r
  refine ⟨B,bh,tb,ab,gh_pool_unpack Z tb pair read,fun b bH => ?_⟩
  obtain ⟨C,s,f,ch,fh,step⟩ := more b bH
  obtain rfl := (show s = i from step.2.2.2.2.1)
  exact ⟨C,f,p,ch,fh,pair,step,gh_pool_unpack Z step.1 pair
    (gh_echo_image Z hw ghPoolStamp gh_pool_stamp_closed true bh tb ab step read)⟩

variable {θ I f g : M.Domain} (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)
include gap wide in
set_option maxHeartbeats 3500000 in
theorem gh_ordinal_recurrent_od_pools :
    ∃ i O, M.IsOrdinal i ∧ Kh_counted_d w i ∧ Kh_counted_d w O ∧
      (∀ z, M.mem z O ↔ M.mem z R ∧ Od_d z) ∧ GhRecurrentOdPool Z w i x O ∧
      ∀ L, M.CardinalLessOrEqual J L w → ∃ y D, M.mem y R ∧ ¬M.mem y L ∧ ¬Od_d y ∧
        Kh_counted_d w D ∧ M.MemberSubset D R ∧ M.mem y D ∧ D ≠ O ∧ GhRecurrentOdPool Z w i y D := by
  obtainₛ O,memO := ⟪z ∈ R | Od_d(z)⟫
  have sub z (h : M.mem z O) := ((memO z).mp h).1
  have sm := gh_od_reals_countable Z gap.real gap.ad gap.dc sub fun z h => ((memO z).mp h).2
  have oh := gh_thin_count Z gap.real sub sm
  have pool : GhCountedOdPool Z O := ⟨w,(omega0_iff_l (ZF.models_kpi_l Z) gap.real.1).mpr rfl,sm,
    fun z => (memO z).trans (and_congr_left fun _ => (gap.real.2 z).trans
      ⟨fn0_of_function_l K,fn0_function_l K⟩)⟩
  obtain ⟨i,oi,si,pos⟩ := gh_ordinal_real_position Z gap.real gap.ad gap.dc gap.xr gap.od
  have ih := gh_counted_subset Z gap.real.1 oi.transitive si (fun _ => id)
  have xh := (gh_counted_omega_reals Z gap.real.1).2 x
    (fn0_of_function_l K ((gap.real.2 x).mp gap.xr))
  obtain ⟨p,pair⟩ := J.total x O
  obtain ⟨A,ta,sa,xa,oa⟩ := gh_hull_support Z gap.real.1 xh oh
  obtain ⟨U,tu,su,_,pairs⟩ := countable_pair_enclosure Z gap.real.1 ta sa
  have ph := gh_counted_subset Z gap.real.1 tu su (tu p (pairs p x O xa oa pair))
  have unique : Formula.satisfies (ghPairEnv i x) ghOrdinalOnly := by
    simp only [ghOrdinalOnly,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1,Formula.satisfies_rename]
    intro y
    exact (ghOrdinalReal_sat_l Z Z.1 _ _ _).trans (pos y)
  have test : Formula.satisfies (ghPairEnv i p) ghPoolStamp :=
    (gh_pool_stamp_read Z.1 i p).mpr ⟨x,O,pair,(memO x).mpr ⟨gap.xr,gap.od⟩,
      (ghCountedOdPool_sat_l Z Z.1 _ _).mpr pool,unique⟩
  obtain ⟨H,space⟩ := gh_hc_exists Z gap.dc gap.real
  obtain ⟨α,T,rank,_,ht,ref⟩ := ZF.lr_reflect_l J Z ghPoolStamp gh_pool_stamp_closed H
  have tt := v_transitive_l J rank
  have inside (z) (zh : Kh_counted_d w z) := tt H ht z ((space z).mpr zh)
  let ne : Nonempty {z // M.mem z T} := ⟨⟨p,inside _ ph⟩⟩
  let ci : (rt_model_l T ne).Domain := ⟨i,inside _ ih⟩
  let cp : (rt_model_l T ne).Domain := ⟨p,inside _ ph⟩
  have refyes := (ref (ghPairEnv i p) (Fin.cases (inside _ ph) (Fin.cases (inside _ ih) (fun j => j.elim0)))).mp test
  have tp : GhMovePoint (M:=M) ghPoolStamp T i p := ⟨inside _ ih,inside _ ph,
    (sc_relative_sat_l tt ne ghPoolStamp gh_pool_stamp_closed (ghPairEnv ci cp) ((ghPairEnv i p).push T)
      .newest (fun j => .bound j.succ) rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))).mp refyes⟩
  have trueTrial := gh_echo_trial Z gap.real.1 gap.dc ghPoolStamp gh_pool_stamp_closed true
    tt inside ph ih oi (show GhRichParam (M:=M) true w i i from rfl) tp
  obtain ⟨e,zero⟩ := KP.exists_empty K
  let ψ := Kh_form_m.of_formula_l ghPoolEchoTest gh_pool_echo_test_closed
  have yes := (gh_pool_echo_test_read Z gap.real gap.dc space e xh ih).mpr ⟨O,p,oh,ph,pair,trueTrial⟩
  refine ⟨i,O,oi,ih,oh,memO,gh_pool_from_trial Z gap.real.1 pair trueTrial,fun L ls => ?_⟩
  obtain ⟨y,yr,out,non,hit⟩ := gh_path_wide Z gap.real gap.ad gap.dc zero ψ wide gap.xr oi ih yes ls
  have yh := (gh_counted_omega_reals Z gap.real.1).2 y (fn0_of_function_l K ((gap.real.2 y).mp yr))
  obtain ⟨D,t,dh,_,yp,trial⟩ := (gh_pool_echo_test_read Z gap.real gap.dc space e yh ih).mp hit
  have recu := gh_pool_from_trial Z gap.real.1 yp trial
  obtain ⟨B,_,tb,_,atB,_⟩ := recu i ih
  have subD := gh_pool_real_subset Z gap.real tb atB
  obtain ⟨_,_,_,yd,_⟩ := atB
  exact ⟨y,D,yr,out,non,dh,subD,yd,fun eq => non ((memO y).mp (eq ▸ yd)).2,recu⟩

#print axioms gh_ordinal_recurrent_od_pools
end UltimateL.Intro.RankMarker

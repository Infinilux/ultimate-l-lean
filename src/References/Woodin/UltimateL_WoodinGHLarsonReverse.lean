import UltimateL_WoodinGHLarsonFiniteJobBounds
import UltimateL_WoodinGHVoteChartedBoundary

/-! Complete the checked-prefix equivalence for the fixed payoff.
The same global generic gives all scheduled requests; the same replay,
input real and original I strategy are used in every finite prefix. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
private theorem larson_pack_run {w D κ I A X o e x y G : M.Domain}
    (xf : M.IsSetFunctionFromTo J x w w) (yf : M.IsSetFunctionFromTo J y w D)
    (dκ : M.MemberSubset D κ)
    (pb : M.IsCartesianProduct J A κ I) (px : M.IsCartesianProduct J X w A)
    (ob : M.mem o I) (eb : M.mem e I) :
    ∃ z, Fn0_d w X z ∧ M.IsLeftFunctionProjection J x z w w ∧
      ∀ i a p b, GhLarsonCell z i a p b ↔ Rd_entry_d i a x ∧ Rd_entry_d i p y ∧
        ((M.mem p G ∧ b=e) ∨ (¬ M.mem p G ∧ b=o)) := by
  classical
  obtainₛ (point) d,df,read := ⟪i ∈ w ↦ b ∈ I | ∃ p, rd_entry0_sat_l(i,p,y) ∧
    (p ∈ G ∧ b = e ∨ p ∉ G ∧
      b = o)⟫ using J
  case value =>
    intro i iw
    obtain ⟨p,_,ip⟩ := yf.2.2 i iw
    by_cases pg : M.mem p G
    · refine ⟨e,eb,⟨p,ip,.inl ⟨pg,rfl⟩⟩,?_⟩
      rintro b ⟨q,iq,⟨_,be⟩|⟨qng,_⟩⟩
      · exact be.symm
      · have pq := yf.1.2 i p q ip iq
        exact (qng (pq ▸ pg)).elim
    · refine ⟨o,ob,⟨p,ip,.inr ⟨pg,rfl⟩⟩,?_⟩
      rintro b ⟨q,iq,⟨qg,_⟩|⟨_,bo⟩⟩
      · have qp := yf.1.2 i q p iq ip
        exact (pg (qp ▸ qg)).elim
      · exact bo.symm
  have tag i p b (ip : Rd_entry_d i p y) : Rd_entry_d i b d ↔
      (M.mem p G ∧ b=e) ∨ (¬ M.mem p G ∧ b=o) := by
    constructor
    · intro ib
      obtain ⟨_,q,iq,hit⟩ := (read i b).mp ib
      exact yf.1.2 i q p iq ip ▸ hit
    · intro hit
      exact (read i b).mpr ⟨yf.input_mem_of_pairMember ip,p,ip,hit⟩
  obtain ⟨v,vf,zv⟩ := td_zip_exists_l Z pb (fn0_of_function_l K (yf.mono_target_l J dκ))
    (fn0_of_function_l K df)
  obtain ⟨z,zf,pack⟩ := td_zip_exists_l Z px (fn0_of_function_l K xf) vf
  have left : M.IsLeftFunctionProjection J x z w w := by
    refine ⟨xf,fun i a => ?_⟩
    constructor
    · intro ia
      obtain ⟨l,_,il⟩ := vf.2.1 i (xf.input_mem_of_pairMember ia)
      obtain ⟨u,ul⟩ := J.total a l
      exact ⟨u,l,(pack i u).mpr ⟨a,l,ia,il,ul⟩,ul⟩
    · rintro ⟨u,l,iu,ul⟩
      obtain ⟨a',l',ia',_,ul'⟩ := (pack i u).mp iu
      exact (J.injective ul' ul).1 ▸ ia'
  refine ⟨z,zf,left,fun i a p b => ⟨?_,?_⟩⟩
  · rintro ⟨u,l,iu,ul,lp⟩
    obtain ⟨a',l',ia',il',ul'⟩ := (pack i u).mp iu
    obtain ⟨aa,ll⟩ := J.injective ul' ul
    have il : Rd_entry_d i l v := ll ▸ il'
    obtain ⟨p',b',ip',ib',lp'⟩ := (zv i l).mp il
    obtain ⟨pp,bb⟩ := J.injective lp' lp
    have ip : Rd_entry_d i p y := pp ▸ ip'
    have ib : Rd_entry_d i b d := bb ▸ ib'
    exact ⟨aa ▸ ia',ip,(tag i p b ip).mp ib⟩
  · rintro ⟨ia,ip,rule⟩
    obtain ⟨l,lp⟩ := J.total p b
    obtain ⟨u,ul⟩ := J.total a l
    have il := (zv i l).mpr ⟨p,b,ip,(tag i p b ip).mpr rule,lp⟩
    exact ⟨u,l,(pack i u).mpr ⟨a,l,ia,il,ul⟩,ul,lp⟩

set_option maxHeartbeats 1700000 in
include Z in
/-- For the single fair replay, every finite obligation row accepts
one genuine prefix of the original real and its play and filter tracks. -/
theorem gh_larson_checked_paths_of_fair_run
    {w κ D I A X P L B τ O sigma o e F G x y : M.Domain}
    (hw : M.IsOmega w) (dκ : M.MemberSubset D κ)
    (legal : ∀ p, M.mem p D → GhLarsonLegalLabel P B p)
    (own : ∀ i, M.mem i w → (M.mem i O ↔ Gm_even_d J w i))
    (pb : M.IsCartesianProduct J A κ I) (px : M.IsCartesianProduct J X w A)
    (ob : M.mem o I) (eb : M.mem e I) (bits : o ≠ e)
    (words : Fseq_space_d J w X F)
    (xf : M.IsSetFunctionFromTo J x w w) (yf : M.IsSetFunctionFromTo J y w D)
    (bf : M.IsSetFunction J B) (follow : Gm_follows_d J true w sigma y)
    (global : GhLarsonFilterOn P L B κ G) (value : GhLarsonValueOn w τ G x)
    (fair : GhLarsonFairWitnesses w G L B τ x y) :
    ∃ z, Fn0_d w X z ∧ M.IsLeftFunctionProjection J x z w w ∧
      ∀ i, M.mem i w → ∃ m, M.mem m w ∧ ∃ s, M.mem s F ∧ Fn0_d m X s ∧
        M.MemberSubset s z ∧
          ghLarsonConcreteSchema.denote (ghLarsonConcreteEnv w κ X P L B τ O sigma o e) i s := by
  classical
  have ow := hw.isOrdinal K
  obtain ⟨z,zf,left,card⟩ := larson_pack_run Z xf yf dκ pb px ob eb
  refine ⟨z,zf,left,fun n nw => ?_⟩
  obtain ⟨m,mw,nm,base,win⟩ := gh_larson_simultaneous_finite_job_bound Z hw nw xf yf bf fair
  obtain ⟨s,sf,restr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K zf) mw
  have memF := (words s).mpr ⟨m,mw,sf⟩
  have sz := (ds_restrict_iff_l J sf (fn0_function_l K zf).1).mp restr
  have cells {i a p b} (hit : GhLarsonCell s i a p b) : GhLarsonCell z i a p b := by
    obtain ⟨u,v,iu,uv,vp⟩ := hit
    exact ⟨u,v,((restr.2 i u).mp iu).2,uv,vp⟩
  have back {i a p b} (im : M.mem i m) (hit : GhLarsonCell z i a p b) : GhLarsonCell s i a p b := by
    obtain ⟨u,v,iu,uv,vp⟩ := hit
    exact ⟨u,v,(restr.2 i u).mpr ⟨im,iu⟩,uv,vp⟩
  have bit_eq {p b} (rule : (M.mem p G ∧ b=e) ∨ (¬ M.mem p G ∧ b=o)) :
      b=e ↔ M.mem p G := by
    rcases rule with ⟨pg,be⟩|⟨ng,bo⟩
    · exact ⟨fun _ => pg,fun _ => be⟩
    · exact ⟨fun be => (bits (bo.symm.trans be)).elim,fun pg => (ng pg).elim⟩
  have picked {i p} (hit : GhLarsonPicked s e i p) : Rd_entry_d i p y ∧ M.mem p G := by
    obtain ⟨a,hit⟩ := hit
    obtain ⟨_,ip,b⟩ := (card i a p e).mp (cells hit)
    exact ⟨ip,(bit_eq b).mp rfl⟩
  have pickBack {i p} (im : M.mem i m) (ip : Rd_entry_d i p y) (pg : M.mem p G) :
      GhLarsonPicked s e i p := by
    obtain ⟨a,_,ia⟩ := xf.2.2 i (yf.input_mem_of_pairMember ip)
    exact ⟨a,back im ((card i a p e).mpr ⟨ia,ip,.inl ⟨pg,rfl⟩⟩)⟩
  obtain ⟨k,km,b,bG,kb⟩ := base
  have somePick : ∃ k, M.mem k w ∧ ∃ p, GhLarsonPicked s e k p :=
    ⟨k,ow.transitive m mw k km,b,pickBack km kb bG⟩
  have check : GhLarsonConcreteCheck w κ X P L B τ O sigma o e n s := by
    refine ⟨⟨m,mw,fn0_of_function_l K sf,nm⟩,somePick,?_,?_,?_,?_,?_,?_⟩
    · intro i in' a p b cp
      obtain ⟨_,ip,tag⟩ := (card i a p b).mp (cells cp)
      refine ⟨legal p (yf.output_mem_of_pairMember ip),tag.elim (fun h => .inr h.2) (fun h => .inl h.2),
        fun eq => global.1 p ((bit_eq tag).mp eq),?_⟩
      intro io
      have iw := ow.transitive n nw i in'
      obtain ⟨h,hf,hy,_⟩ := ds_prefix_l J Z hw yf iw
      have rule : GhLarsonHistory κ i s h := by
        refine ⟨fn0_of_function_l K (hf.mono_target_l J dκ),?_⟩
        intro j ji q _
        constructor
        · intro jq
          have jy := ((hy.2 j q).mp jq).2
          have jm := nm j ((ow.mem nw).transitive i in' j ji)
          obtain ⟨d,_,jd⟩ := xf.2.2 j (yf.input_mem_of_pairMember jy)
          by_cases qg : M.mem q G
          · exact ⟨d,e,back jm ((card j d q e).mpr ⟨jd,jy,.inl ⟨qg,rfl⟩⟩)⟩
          · exact ⟨d,o,back jm ((card j d q o).mpr ⟨jd,jy,.inr ⟨qg,rfl⟩⟩)⟩
        · rintro ⟨d,b,cq⟩
          exact (hy.2 j q).mpr ⟨ji,((card j d q b).mp (cells cq)).2.1⟩
      exact ⟨h,rule,follow i iw ((own i iw).mp io) h hy p ip⟩
    · intro i _ j _ a a' p b b' c c'
      have tag := ((card i a p b).mp (cells c)).2.2
      have tag' := ((card j a' p b').mp (cells c')).2.2
      rcases tag with ⟨pg,be⟩|⟨ng,bo⟩
      · exact be.trans ((bit_eq tag').mpr pg).symm
      · rcases tag' with ⟨pg,_⟩|⟨_,bo'⟩
        · exact (ng pg).elim
        · exact bo.trans bo'.symm
    · intro i _ j _ p a q b pi qj qP pq
      obtain ⟨_,pg⟩ := picked pi
      obtain ⟨_,jq,tag⟩ := (card j a q b).mp (cells qj)
      have qκ := dκ q (yf.output_mem_of_pairMember jq)
      exact (bit_eq tag).mpr (global.2.2.2.1 p pg q qP qκ pq)
    · intro i in' j jn p q pi qj
      obtain ⟨ip,pg⟩ := picked pi
      obtain ⟨jq,qg⟩ := picked qj
      obtain ⟨l,lm,r,rg,lr,rp,rq⟩ := (win i j in' jn).2.2 p pg q qg ip jq
      exact ⟨l,ow.transitive m mw l lm,r,pickBack lm lr rg,rp,rq⟩
    · intro i in' a j b R hit jr
      have ij := ((card i a j b).mp (cells hit)).2.1
      obtain ⟨l,lm,r,rg,lr,rR⟩ := (win i i in' in').2.1 j R ij jr
      exact ⟨l,ow.transitive m mw l lm,r,pickBack lm lr rg,rR⟩
    · intro i in' a p b hit
      have ia := ((card i a p b).mp (cells hit)).1
      obtain ⟨l,lm,r,rg,lr,name⟩ := (win i i in' in').1 a ia
      refine ⟨⟨l,ow.transitive m mw l lm,r,pickBack lm lr rg,name⟩,?_⟩
      intro j _ q d qj nd
      obtain ⟨_,qg⟩ := picked qj
      have id' := (value i d).mpr ⟨xf.input_mem_of_pairMember ia,q,qg,nd⟩
      exact xf.1.2 i d a id' ia
  exact ⟨m,mw,s,memF,fn0_of_function_l K sf,sz,
    (gh_larson_concrete_schema_sat Z w κ X P L B τ O sigma o e n s).mpr check⟩

set_option maxHeartbeats 1200000 in
include Z in
/-- Larson's tree construction with both directions for one and the
same payoff E. The global coverage premise is precisely the relevant
direction of being a generic code for E. The local sound clause is the
part of the original winning payoff used here; no extra strategy or
closed-fiber hypothesis occurs. -/
theorem gh_larson_projection_of_generic_code_and_iwin
    {w κ D H O sigma P L B τ Runs W A X I o e F E : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal J w κ)
    (dκ : M.MemberSubset D κ) (arena : ∀ p, M.mem p D ↔ GhLarsonLegalLabel P B p)
    (hist : Fseq_space_d J w D H) (runs : M.IsFunctionSpace J Runs w D)
    (parity : Gs_parity_d (M:=M) w O)
    (iwin : GhOrdinalWin (M:=M) true w D H O Runs W sigma)
    (sound : ∀ y, M.mem y W → GhLarsonSoundRun w P L B τ E y)
    (coverage : ∀ x, Fn0_d w w x → M.mem x E →
      ∃ G, GhLarsonFilterOn P L B κ G ∧ GhLarsonValueOn w τ G x)
    (bf : M.IsSetFunction J B) (ib : M.MemberSubset I w)
    (pb : M.IsCartesianProduct J A κ I) (px : M.IsCartesianProduct J X w A)
    (ob : M.mem o I) (eb : M.mem e I) (bits : o ≠ e)
    (words : Fseq_space_d J w X F) : GhOrdinaryProjection Z w κ E := by
  have own := (gs_parity_iff_l Z hw).mp parity
  have strategy := (gh_ordinal_win_iff_native Z true hw hist runs parity).mp iwin
  apply gh_larson_ordinal_projection_of_finite_schema Z hw inf ib pb px
    ghLarsonConcreteSchema (ghLarsonConcreteEnv w κ X P L B τ O sigma o e)
  intro x xf
  constructor
  · intro xe
    obtain ⟨G,global,value⟩ := coverage x xf xe
    have gD : M.MemberSubset G D := fun p pg => (arena p).mpr (.inl (global.1 p pg))
    obtain ⟨y,yf,follow,fair⟩ := gh_larson_fair_witness_run Z hw inf.1.1 dκ gD hist
      (fn0_function_l K strategy.1) own bf (fn0_function_l K xf) global value
    exact gh_larson_checked_paths_of_fair_run Z hw dκ (fun p pD => (arena p).mp pD) own pb px ob eb bits
      words (fn0_function_l K xf) yf bf follow global value fair
  · rintro ⟨z,zf,xleft,checks⟩
    have localTests i (iw : M.mem i w) : ∃ s, M.MemberSubset s z ∧
        GhLarsonConcreteCheck w κ X P L B τ O sigma o e i s := by
      obtain ⟨_,_,s,_,_,sz,ok⟩ := checks i iw
      exact ⟨s,sz,(gh_larson_concrete_schema_sat Z w κ X P L B τ O sigma o e i s).mp ok⟩
    obtain ⟨y,Y,G,yf,follow,legal,range,filt,value⟩ :=
      gh_larson_filter_value_of_local_tests Z hw pb px own zf xleft localTests
    have yD : M.IsSetFunctionFromTo J y w D := by
      refine ⟨yf.1,yf.2.1,fun i iw => ?_⟩
      obtain ⟨p,_,ip⟩ := yf.2.2 i iw
      exact ⟨p,(arena p).mpr (legal i p ip),ip⟩
    have yw : M.mem y W := strategy.2 y (fn0_of_function_l K yD) follow
    exact sound y yw Y G x range xf filt value

#print axioms gh_larson_checked_paths_of_fair_run
#print axioms gh_larson_projection_of_generic_code_and_iwin
end UltimateL.Intro.RankMarker

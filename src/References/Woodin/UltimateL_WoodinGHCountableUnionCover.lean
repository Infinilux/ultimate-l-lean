import UltimateL_WoodinGHVoteChartedBoundary
import YesMetaZFC.SetTheory.CountableChain

/-! The alphabets admitting a real measure catalog are closed under internal
increasing countable unions. In particular a *first* failure cannot occur
at a countable cofinality limit. Nothing about a complementing tree is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R K' P N X Y U V g n : M.Domain}

private set_predicate GhConeUp / ghConeUp_m (X V U) in M :=
  ⟪∀ A, A ∈ U ↔ A ⊆ X ∧ ∃ C ∈ V, C ⊆ A⟫

include Z in
private theorem gh_concentrated_trace (hw : M.IsOmega w)
    (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U) (yu : M.mem Y U) :
    ∃ V, Maximal_d (ℳ := M) Y V ∧ FilterZF.Cc_d w Y V ∧ GhConeUp (M := M) X V U := by
  obtainₛ V,read := ⟪C ∈ U | C ⊆ Y⟫
  have yx := u.1.1 Y yu
  have vf : IsFilter_d (ℳ := M) Y V := by
    refine ⟨fun A av => ((read A).mp av).2,(read Y).mpr ⟨yu,fun _ h => h⟩,?_,?_⟩
    · intro A B av ab bY
      exact (read B).mpr ⟨u.1.2.2.1 A B ((read A).mp av).1 ab (fun b h => yx b (bY b h)),bY⟩
    · intro A B av bv
      obtain ⟨C,cu,ca,cb⟩ := u.1.2.2.2 A B ((read A).mp av).1 ((read B).mp bv).1
      exact ⟨C,(read C).mpr ⟨cu,fun c h => ((read A).mp av).2 c (ca c h)⟩,ca,cb⟩
  have v : Maximal_d (ℳ := M) Y V := by
    apply maximal_of_decides_d K vf (fun A av => u.2.1 A ((read A).mp av).1)
    intro A B ay cut
    obtainₛ W,compl := ⟪a ∈ X | a ∉ A⟫
    obtainₛ F,pow := ⟪𝒫(X)⟫
    rcases maximal_decides_d K pow u (fun a h => yx a (ay a h)) compl with yes|no
    · exact .inl ((read A).mpr ⟨yes,ay⟩)
    · obtain ⟨C,cu,cw,cy⟩ := u.1.2.2.2 W Y no yu
      have by' : M.MemberSubset B Y := fun b hb => ((cut b).mp hb).1
      exact .inr ((read B).mpr ⟨u.1.2.2.1 C B cu
        (fun c h => (cut c).mpr ⟨cy c h,((compl c).mp (cw c h)).2⟩) (fun b h => yx b (by' b h)),by'⟩)
  refine ⟨V,v,?_,?_⟩
  · intro F ff
    have fu := (fn0_function_l K ff).mono_target_l J (fun A av => ((read A).mp av).1)
    obtain ⟨a,_,hit⟩ := cc F (fn0_of_function_l K fu)
    obtain ⟨z,_,zw⟩ := hw.1.1
    obtain ⟨C,cv,c⟩ := ff.2.1 z zw
    exact ⟨a,((read C).mp cv).2 a (hit z C zw c),hit⟩
  · intro A
    refine ⟨fun au => ⟨u.1.1 A au,?_⟩,fun ⟨ax,C,cv,ca⟩ =>
      u.1.2.2.1 C A ((read C).mp cv).1 ca ax⟩
    obtain ⟨C,cu,cy,ca⟩ := u.1.2.2.2 Y A yu au
    exact ⟨C,(read C).mpr ⟨cu,cy⟩,ca⟩

theorem gh_measure_concentrates_on_stage (hw : M.IsOmega w) (seq : M.IsSetFunctionFromTo J g w K')
    (inc : Cc_increasing_d J g) (un : Cc_union_d J g P)
    (nw : M.mem n w) (words : Rq_words_d n P X)
    (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U) :
    ∃ i p Y, M.mem i w ∧ Rd_entry_d i p g ∧ Rq_words_d n p Y ∧ M.mem Y U := by
  obtainₛ S,pow := ⟪𝒫(X)⟫
  apply Classical.byContradiction
  intro no
  obtainₛ (point) h,hf,read := ⟪i ∈ w ↦ C ∈ U | ∃ p, rd_entry0_sat_l(i,p,g) ∧
    ∀ t, t ∈ C ↔ t ∈ X ∧ ¬ Fn0_d(n,p,t)⟫ using J
  case value =>
    intro i iw
    obtain ⟨p,_,ip⟩ := seq.2.2 i iw
    have sub : M.MemberSubset p P := fun a ap => (un a).mpr ⟨i,p,ip,ap⟩
    obtain ⟨Y,ys⟩ := ZF.exists_functionSpace Z J n p
    have wr := (rq_words_l Z).mpr ys
    have yx : M.MemberSubset Y X := fun t ty => (words t).mpr
      (fn0_of_function_l K ((ys t).mp ty |>.mono_target_l J sub))
    obtainₛ C,cut := ⟪t ∈ X | t ∉ Y⟫
    have cu := (maximal_decides_d K pow u yx cut).resolve_left (fun yu => no ⟨i,p,Y,iw,ip,wr,yu⟩)
    have spec t := (cut t).trans (and_congr_right fun _ => not_congr (wr t))
    refine ⟨C,cu,⟨p,ip,spec⟩,?_⟩
    rintro B ⟨p',ip',s⟩
    obtain rfl := seq.1.2 _ _ _ ip ip'
    exact Z.1.eq_of_same_members C B fun t => (spec t).trans (s t).symm
  obtain ⟨t,tx,all⟩ := cc h (fn0_of_function_l K hf)
  obtain ⟨i,p,ip,tp⟩ := ZF.cc_fseq_bound_l J Z hw seq inc un nw (fn0_function_l K ((words t).mp tx))
  have iw := seq.input_mem_of_pairMember ip
  obtain ⟨C,_,ic⟩ := hf.2.2 i iw
  obtain ⟨p',ip',s⟩ := ((read i C).mp ic).2
  obtain rfl := seq.1.2 _ _ _ ip ip'
  exact ((s t).mp (all i C iw ic)).2 (fn0_of_function_l K tp)

private set_predicate GhCoverAtStage / ghCoverAtStage_m (w R g i L) in M using J, Z.1 :=
  ⟪∃ p, rd_entry0_sat_l(i,p,g) ∧ Formula.satisfies_isFunction_iff(L) ∧
    ∀ n ∈ w, ∀ V, GhPoolEntry(w,p,n,V) → ∃ r ∈ R, rd_entry0_sat_l(r,V,L)⟫

set_option maxHeartbeats 2000000 in
theorem gh_measure_cover_countable_union (real : Baire_d J w R) (dc : Dc_d J w)
    (seq : M.IsSetFunctionFromTo J g w K') (inc : Cc_increasing_d J g) (un : Cc_union_d J g P)
    (localCover : ∀ i p, Rd_entry_d i p g → GhMeasureCover Z w R p) :
    GhMeasureCover Z w R P := by
  let φ : BinarySchema 3 := ⟨closedₛ ghCoverAtStage_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [g,R,w].get i,fun _ => w⟩
  have sat i L : φ.denote ρ i L ↔ GhCoverAtStage Z w R g i L := by
    simp only [φ,schema_read,ghCoverAtStage_sat_l Z]
    rfl
  obtain ⟨_,B,bf,stage⟩ := gh_countable_collect Z real.1 dc φ ρ (by
    intro i iw
    obtain ⟨p,_,ip⟩ := seq.2.2 i iw
    obtain ⟨L,fn,onto⟩ := localCover i p ip
    exact ⟨L,(sat i L).mpr ⟨p,ip,fn,onto⟩⟩)
  obtain ⟨D,words⟩ := ZF.fseq_space_exists_l J Z real.1 P
  obtainₛ C,cp := ⟪𝒫(D)⟫
  obtainₛ S,sp := ⟪𝒫(C)⟫
  obtainₛ W,big := ⟪R ∪ S⟫
  obtainₛ G,rel,read := ⟪q,U ∈ W | q ∈ R ∧ ∃ r ∈ R, ∃ b ∈ R, ∃ i ∈ w, ∃ n ∈ w,
    GhProbeKey(w,b,i,q) ∧ GhProbeKey(w,r,n,b) ∧ ∃ L V X,
    rd_entry0_sat_l(i,L,B) ∧ rd_entry0_sat_l(r,V,L) ∧ Rq_words_d(n,P,X) ∧ GhConeUp(X,V,U)⟫ using J
  refine ⟨G,⟨rel.1,?_⟩,?_⟩
  · intro q U V qu qv
    obtain ⟨_,_,qr,r,rr,b,br,i,_,n,_,a,c,L,V',X,il,rv,xs,lu⟩ := (read q U).mp qu
    obtain ⟨_,_,_,s,sr,b',b'r,j,_,m,_,a',c',L',V'',Y,jl,sv,ys,lv⟩ := (read q V).mp qv
    obtain ⟨rfl,rfl⟩ := gh_probe_key_decode Z real br b'r qr a a'
    obtain ⟨rfl,rfl⟩ := gh_probe_key_decode Z real rr sr br c c'
    obtain rfl := (fn0_function_l K bf).1.2 _ _ _ il jl
    obtain ⟨_,_,fn,_⟩ := (sat i L).mp (stage i L il)
    obtain rfl := fn.2 _ _ _ rv sv
    obtain rfl := Z.1.eq_of_same_members X Y fun a => (xs a).trans (ys a).symm
    exact Z.1.eq_of_same_members _ _ fun a => (lu a).trans (lv a).symm
  · rintro n nw U ⟨X,xs,u,cc⟩
    obtain ⟨i,p,Y,iw,ip,ys,yu⟩ := gh_measure_concentrates_on_stage Z real.1 seq inc un nw xs u cc
    obtain ⟨V,v,vcc,lift⟩ := gh_concentrated_trace Z real.1 u cc yu
    obtain ⟨L,_,il⟩ := bf.2.1 i iw
    obtain ⟨p',ip',_,enum⟩ := (sat i L).mp (stage i L il)
    obtain rfl := seq.1.2 _ _ _ ip ip'
    obtain ⟨r,rr,rv⟩ := enum n nw V ⟨Y,ys,v,vcc⟩
    obtain ⟨b,br,c⟩ := gh_probe_key Z real rr nw
    obtain ⟨q,qr,a⟩ := gh_probe_key Z real br iw
    have sub := gh_words_inside Z words nw xs
    have us := (sp U).mpr fun A au => (cp A).mpr fun t ta => sub t (u.1.1 A au t ta)
    exact ⟨q,qr,(read q U).mpr ⟨(big q).mpr (.inl qr),(big U).mpr (.inr us),
      qr,r,rr,b,br,i,iw,n,nw,a,c,L,V,X,il,rv,xs,lift⟩⟩

#print axioms gh_measure_concentrates_on_stage
#print axioms gh_measure_cover_countable_union
end UltimateL.Intro.RankMarker
